(() => {
  "use strict";

  const canvas = document.getElementById("gameCanvas");
  const ctx = canvas.getContext("2d");

  const WIDTH = 960;
  const HEIGHT = 560;
  const TOTAL_LAPS = 3;
  const ROAD_WIDTH = 188;
  const ROAD_HALF = ROAD_WIDTH / 2;
  const TRACK_SAMPLES = 420;
  const DRIVER_COUNT = 6;

  const keys = new Set();
  const touchControls = new Set();
  const particles = [];
  const trackPoints = [];
  const trackCumulative = [0];
  const scenery = [];
  const driverCatalog = [
    { name: "NOVA", color: "#f25d4c", skill: 1.02, lane: -38 },
    { name: "VECTOR", color: "#6dd8dc", skill: 0.98, lane: 35 },
    { name: "RIVET", color: "#bd8cf4", skill: 1.01, lane: -13 },
    { name: "KAI", color: "#f4c968", skill: 0.96, lane: 12 },
    { name: "ECHO", color: "#91b5a2", skill: 0.94, lane: 52 },
  ];

  const refs = {
    canvasWrap: document.getElementById("canvasWrap"),
    overlay: document.getElementById("screenOverlay"),
    overlayKicker: document.getElementById("overlayKicker"),
    overlayTitle: document.getElementById("overlayTitle"),
    overlayCopy: document.getElementById("overlayCopy"),
    overlayMetrics: document.getElementById("overlayMetrics"),
    overlayPrimary: document.getElementById("overlayPrimary"),
    overlaySecondary: document.getElementById("overlaySecondary"),
    overlayHint: document.getElementById("overlayHint"),
    lapValue: document.getElementById("lapValue"),
    positionValue: document.getElementById("positionValue"),
    timerValue: document.getElementById("timerValue"),
    speedValue: document.getElementById("speedValue"),
    gaugeSpeed: document.getElementById("gaugeSpeed"),
    speedGauge: document.getElementById("speedGauge"),
    nitroValue: document.getElementById("nitroValue"),
    nitroFill: document.getElementById("nitroFill"),
    sectorValue: document.getElementById("sectorValue"),
    telemetrySector: document.getElementById("telemetrySector"),
    throttleValue: document.getElementById("throttleValue"),
    throttleFill: document.getElementById("throttleFill"),
    gripValue: document.getElementById("gripValue"),
    gripFill: document.getElementById("gripFill"),
    bestLapValue: document.getElementById("bestLapValue"),
    leaderboardRows: document.getElementById("leaderboardRows"),
    leaderLap: document.getElementById("leaderLap"),
    pauseButton: document.getElementById("pauseButton"),
    headerRestart: document.getElementById("headerRestart"),
  };

  let devicePixelRatio = 1;
  let gameState = "menu";
  let countdown = 0;
  let raceTime = 0;
  let lastLapStart = 0;
  let lapTimes = [];
  let bestLap = null;
  let previousProgress = 0.005;
  let scenerySeed = 4291;
  let exhaustTimer = 0;
  let leaderboardTimer = 0;
  let eventMessage = "RACE READY";
  let eventMessageTimer = 0;
  let player;
  let aiCars = [];
  let camera = { x: 1050, y: 760 };

  function clamp(value, min, max) {
    return Math.max(min, Math.min(max, value));
  }

  function wrap01(value) {
    return ((value % 1) + 1) % 1;
  }

  function lerp(a, b, amount) {
    return a + (b - a) * amount;
  }

  function formatTime(seconds) {
    if (!Number.isFinite(seconds)) return "00:00.00";
    const minutes = Math.floor(seconds / 60).toString().padStart(2, "0");
    const remainder = (seconds % 60).toFixed(2).padStart(5, "0");
    return `${minutes}:${remainder}`;
  }

  function formatShortTime(seconds) {
    if (!Number.isFinite(seconds)) return "—:—";
    const minutes = Math.floor(seconds / 60);
    const remainder = (seconds % 60).toFixed(2).padStart(5, "0");
    return `${minutes}:${remainder}`;
  }

  function seededRandom() {
    scenerySeed = (scenerySeed * 1664525 + 1013904223) >>> 0;
    return scenerySeed / 4294967296;
  }

  function rawTrackPoint(progress) {
    const angle = progress * Math.PI * 2;
    return {
      x: 1060 + Math.cos(angle) * 650 + Math.cos(angle * 2) * 72,
      y: 760 + Math.sin(angle) * 365 + Math.sin(angle * 2) * 30,
    };
  }

  function buildTrack() {
    let length = 0;
    for (let index = 0; index < TRACK_SAMPLES; index += 1) {
      trackPoints.push(rawTrackPoint(index / TRACK_SAMPLES));
      if (index > 0) {
        const previous = trackPoints[index - 1];
        const current = trackPoints[index];
        length += Math.hypot(current.x - previous.x, current.y - previous.y);
        trackCumulative.push(length);
      }
    }
    const closing = Math.hypot(trackPoints[0].x - trackPoints[TRACK_SAMPLES - 1].x, trackPoints[0].y - trackPoints[TRACK_SAMPLES - 1].y);
    length += closing;
    trackCumulative.push(length);
    return length;
  }

  const trackLength = buildTrack();

  function getTrackPoint(progress) {
    const wrapped = wrap01(progress);
    const scaled = wrapped * TRACK_SAMPLES;
    const index = Math.floor(scaled) % TRACK_SAMPLES;
    const nextIndex = (index + 1) % TRACK_SAMPLES;
    const amount = scaled - Math.floor(scaled);
    const point = {
      x: lerp(trackPoints[index].x, trackPoints[nextIndex].x, amount),
      y: lerp(trackPoints[index].y, trackPoints[nextIndex].y, amount),
    };
    const previous = trackPoints[(index - 1 + TRACK_SAMPLES) % TRACK_SAMPLES];
    const next = trackPoints[nextIndex];
    const tangentLength = Math.hypot(next.x - previous.x, next.y - previous.y) || 1;
    const tangent = {
      x: (next.x - previous.x) / tangentLength,
      y: (next.y - previous.y) / tangentLength,
    };
    return {
      ...point,
      tangent,
      normal: { x: -tangent.y, y: tangent.x },
      angle: Math.atan2(tangent.y, tangent.x),
    };
  }

  function nearestTrack(x, y) {
    let bestDistanceSquared = Infinity;
    let bestProgress = 0;
    let bestPoint = trackPoints[0];

    for (let index = 0; index < TRACK_SAMPLES; index += 1) {
      const start = trackPoints[index];
      const end = trackPoints[(index + 1) % TRACK_SAMPLES];
      const abx = end.x - start.x;
      const aby = end.y - start.y;
      const lengthSquared = abx * abx + aby * aby || 1;
      const projection = clamp(((x - start.x) * abx + (y - start.y) * aby) / lengthSquared, 0, 1);
      const pointX = start.x + abx * projection;
      const pointY = start.y + aby * projection;
      const dx = x - pointX;
      const dy = y - pointY;
      const distanceSquared = dx * dx + dy * dy;
      if (distanceSquared < bestDistanceSquared) {
        bestDistanceSquared = distanceSquared;
        bestPoint = { x: pointX, y: pointY };
        const segmentLength = Math.sqrt(lengthSquared);
        const progressDistance = trackCumulative[index] + segmentLength * projection;
        bestProgress = wrap01(progressDistance / trackLength);
      }
    }

    return {
      distance: Math.sqrt(bestDistanceSquared),
      progress: bestProgress,
      point: getTrackPoint(bestProgress),
      rawPoint: bestPoint,
    };
  }

  function buildScenery() {
    scenerySeed = 4291;
    let attempts = 0;
    while (scenery.length < 158 && attempts < 900) {
      attempts += 1;
      const x = 150 + seededRandom() * 1820;
      const y = 95 + seededRandom() * 1330;
      const nearest = nearestTrack(x, y);
      if (nearest.distance < ROAD_HALF + 78) continue;
      const roll = seededRandom();
      scenery.push({
        x,
        y,
        size: 0.7 + seededRandom() * 0.8,
        rotation: seededRandom() * Math.PI * 2,
        type: roll < 0.48 ? "tree" : roll < 0.68 ? "block" : roll < 0.86 ? "light" : "sign",
        hue: seededRandom(),
      });
    }
  }

  buildScenery();

  function makeVehicleAt(progress, laneOffset) {
    const trackPoint = getTrackPoint(progress);
    return {
      x: trackPoint.x + trackPoint.normal.x * laneOffset,
      y: trackPoint.y + trackPoint.normal.y * laneOffset,
      angle: trackPoint.angle,
    };
  }

  function resetVehicles() {
    const start = makeVehicleAt(0.006, -26);
    player = {
      ...start,
      speed: 0,
      nitro: 100,
      boosting: false,
      throttle: 0,
      brake: 0,
      steering: 0,
      progress: 0.006,
      distance: 0.006,
      completedLaps: 0,
      offroadTime: 0,
      grip: 100,
    };

    const gridPositions = [-0.026, -0.052, -0.079, -0.106, -0.133];
    aiCars = driverCatalog.map((driver, index) => {
      const distance = gridPositions[index];
      const vehicle = makeVehicleAt(distance, driver.lane);
      return {
        ...vehicle,
        ...driver,
        distance,
        progress: wrap01(distance),
        speed: 0,
        targetSpeed: 264 + index * 7,
        phase: index * 1.7,
      };
    });

    camera = { x: player.x, y: player.y };
    particles.length = 0;
    previousProgress = player.progress;
    exhaustTimer = 0;
  }

  function inputState() {
    const left = keys.has("ArrowLeft") || keys.has("KeyA") || touchControls.has("left");
    const right = keys.has("ArrowRight") || keys.has("KeyD") || touchControls.has("right");
    const throttle = keys.has("ArrowUp") || keys.has("KeyW") || touchControls.has("accelerate");
    const brake = keys.has("ArrowDown") || keys.has("KeyS") || touchControls.has("brake");
    const boost = keys.has("Space") || keys.has("ShiftLeft") || keys.has("ShiftRight") || touchControls.has("boost");
    return {
      left,
      right,
      throttle,
      brake,
      boost,
      steering: (right ? 1 : 0) - (left ? 1 : 0),
    };
  }

  function setEventMessage(message, duration = 1.7) {
    eventMessage = message;
    eventMessageTimer = duration;
  }

  function startRace() {
    resetVehicles();
    raceTime = 0;
    lastLapStart = 0;
    lapTimes = [];
    bestLap = null;
    gameState = "countdown";
    countdown = 3;
    eventMessage = "GRID LOCKED";
    eventMessageTimer = 0;
    showCountdown();
    updateHUD();
  }

  function returnToGrid() {
    resetVehicles();
    raceTime = 0;
    lapTimes = [];
    bestLap = null;
    gameState = "menu";
    setEventMessage("RACE READY", 0);
    showStartOverlay();
    updateHUD();
  }

  function togglePause() {
    if (gameState === "racing") {
      gameState = "paused";
      showPausedOverlay();
    } else if (gameState === "paused") {
      gameState = "racing";
      hideOverlay();
    }
  }

  function finishRace() {
    gameState = "finished";
    const standings = getStandings();
    const position = standings.findIndex((driver) => driver.id === "player") + 1;
    showFinishedOverlay(position);
    setEventMessage("FINISH LINE", 0);
  }

  function showStartOverlay() {
    refs.overlay.classList.remove("countdown-mode");
    refs.overlay.classList.add("is-visible");
    refs.overlayKicker.innerHTML = 'QUALIFYING RUN <i></i>';
    refs.overlayTitle.innerHTML = "Pulse<br /><span>Circuit</span>";
    refs.overlayCopy.innerHTML = "Three laps. One clean line.<br />Own the night.";
    refs.overlayMetrics.innerHTML = '<div><b>03</b><span>LAPS</span></div><div><b>06</b><span>DRIVERS</span></div><div><b>4.8<span>KM</span></b><span>LOOP</span></div>';
    refs.overlayPrimary.textContent = "Start race ";
    const arrow = document.createElement("span");
    arrow.textContent = "↗";
    refs.overlayPrimary.appendChild(arrow);
    refs.overlaySecondary.textContent = "How to drive";
    refs.overlaySecondary.hidden = false;
    refs.overlayPrimary.hidden = false;
    refs.overlayHint.innerHTML = '<span><kbd>W</kbd><kbd>A</kbd><kbd>S</kbd><kbd>D</kbd> drive</span><span><kbd>SPACE</kbd> nitro</span>';
  }

  function showHelpOverlay() {
    refs.overlay.classList.remove("countdown-mode");
    refs.overlay.classList.add("is-visible");
    refs.overlayKicker.innerHTML = 'DRIVER BRIEFING <i></i>';
    refs.overlayTitle.innerHTML = "Drive<br /><span>clean.</span>";
    refs.overlayCopy.innerHTML = "Hold W to build speed. Tap A / D for a smooth line.<br />Save nitro for the long straights.";
    refs.overlayMetrics.innerHTML = '<div><b>W</b><span>ACCELERATE</span></div><div><b>A / D</b><span>STEER</span></div><div><b>SPACE</b><span>NITRO</span></div>';
    refs.overlayPrimary.textContent = "Start race ";
    const arrow = document.createElement("span");
    arrow.textContent = "↗";
    refs.overlayPrimary.appendChild(arrow);
    refs.overlaySecondary.textContent = "Back";
    refs.overlaySecondary.hidden = false;
    refs.overlayPrimary.hidden = false;
    refs.overlayHint.innerHTML = '<span><kbd>S</kbd> brake / reverse</span><span><kbd>P</kbd> pause anytime</span>';
  }

  function showCountdown() {
    refs.overlay.classList.add("is-visible", "countdown-mode");
    refs.overlayKicker.innerHTML = "GRID LOCKED <i></i>";
    refs.overlayTitle.textContent = Math.max(1, Math.ceil(countdown));
    refs.overlayCopy.textContent = "GET READY";
    refs.overlayMetrics.innerHTML = "";
    refs.overlayPrimary.hidden = true;
    refs.overlaySecondary.hidden = true;
    refs.overlayHint.textContent = "";
  }

  function showPausedOverlay() {
    refs.overlay.classList.remove("countdown-mode");
    refs.overlay.classList.add("is-visible");
    refs.overlayKicker.innerHTML = "RACE PAUSED <i></i>";
    refs.overlayTitle.innerHTML = "Hold<br /><span>position.</span>";
    refs.overlayCopy.innerHTML = "The grid is waiting for you.<br />Your lap clock is on hold.";
    refs.overlayMetrics.innerHTML = `<div><b>${formatTime(raceTime)}</b><span>RACE TIME</span></div><div><b>${String(Math.min(TOTAL_LAPS, player.completedLaps + 1)).padStart(2, "0")}</b><span>LAP</span></div>`;
    refs.overlayPrimary.textContent = "Resume race ";
    const arrow = document.createElement("span");
    arrow.textContent = "↗";
    refs.overlayPrimary.appendChild(arrow);
    refs.overlaySecondary.textContent = "Back to grid";
    refs.overlayPrimary.hidden = false;
    refs.overlaySecondary.hidden = false;
    refs.overlayHint.innerHTML = '<span><kbd>P</kbd> resume</span><span><kbd>R</kbd> restart</span>';
  }

  function showFinishedOverlay(position) {
    refs.overlay.classList.remove("countdown-mode");
    refs.overlay.classList.add("is-visible");
    const resultLabel = position === 1 ? "P1 / CLEAN SWEEP" : `P${position} / CHECKERED FLAG`;
    refs.overlayKicker.innerHTML = `${resultLabel} <i></i>`;
    refs.overlayTitle.innerHTML = position === 1 ? "Night<br /><span>owned.</span>" : "Race<br /><span>complete.</span>";
    refs.overlayCopy.innerHTML = `You brought it home in <b>${formatTime(raceTime)}</b>.<br />The city lights are still on.`;
    refs.overlayMetrics.innerHTML = `<div><b>${formatShortTime(bestLap)}</b><span>BEST LAP</span></div><div><b>${String(position).padStart(2, "0")}</b><span>POSITION</span></div><div><b>${String(Math.round(player.nitro)).padStart(3, "0")}%</b><span>NITRO LEFT</span></div>`;
    refs.overlayPrimary.textContent = "Race again ";
    const arrow = document.createElement("span");
    arrow.textContent = "↗";
    refs.overlayPrimary.appendChild(arrow);
    refs.overlaySecondary.textContent = "Back to grid";
    refs.overlayPrimary.hidden = false;
    refs.overlaySecondary.hidden = false;
    refs.overlayHint.innerHTML = '<span><kbd>R</kbd> quick restart</span><span>personal best saved this run</span>';
  }

  function hideOverlay() {
    refs.overlay.classList.remove("is-visible", "countdown-mode");
  }

  function respawnPlayer(trackInfo) {
    const point = trackInfo.point;
    player.x = point.x + point.normal.x * -18;
    player.y = point.y + point.normal.y * -18;
    player.angle = point.angle;
    player.speed = 92;
    player.offroadTime = 0;
    previousProgress = point.progress;
    setEventMessage("BACK ON LINE", 1.2);
  }

  function updatePlayer(delta) {
    const input = inputState();
    const before = nearestTrack(player.x, player.y);
    const offRoad = before.distance > ROAD_HALF + 18;
    const throttle = input.throttle ? 1 : 0;
    const braking = input.brake ? 1 : 0;
    const canBoost = input.boost && player.nitro > 1 && player.speed > 40 && !offRoad;

    player.throttle = throttle;
    player.brake = braking;
    player.steering = input.steering;
    player.boosting = canBoost;

    if (throttle) player.speed += 285 * delta;
    else player.speed -= (player.speed > 35 ? 47 : 22) * delta;
    if (braking) player.speed -= 350 * delta;

    if (canBoost) {
      player.speed += 340 * delta;
      player.nitro -= 30 * delta;
    } else {
      player.nitro += (throttle ? 9 : 14) * delta;
    }

    if (offRoad) player.speed -= 165 * delta;
    const maximumSpeed = canBoost ? 530 : offRoad ? 175 : 405;
    player.speed = clamp(player.speed, 0, maximumSpeed);
    player.nitro = clamp(player.nitro, 0, 100);

    if (Math.abs(input.steering) > 0 && player.speed > 12) {
      const turnRate = 0.58 + player.speed / 520;
      player.angle += input.steering * turnRate * delta;
    }

    player.x += Math.cos(player.angle) * player.speed * delta;
    player.y += Math.sin(player.angle) * player.speed * delta;

    const after = nearestTrack(player.x, player.y);
    player.progress = after.progress;
    player.distance = player.completedLaps + player.progress;
    player.grip = clamp(100 - Math.max(0, after.distance - 50) * 1.25, 15, 100);

    if (after.distance > ROAD_HALF + 18) player.offroadTime += delta;
    else player.offroadTime = Math.max(0, player.offroadTime - delta * 2.5);

    if (player.offroadTime > 1.75 || after.distance > 330) respawnPlayer(after);

    if (player.speed > 70 && raceTime > 4 && previousProgress > 0.84 && player.progress < 0.16) {
      player.completedLaps += 1;
      player.distance = player.completedLaps + player.progress;
      const lapTime = raceTime - lastLapStart;
      lapTimes.push(lapTime);
      lastLapStart = raceTime;
      if (bestLap === null || lapTime < bestLap) bestLap = lapTime;
      setEventMessage(`LAP ${Math.min(TOTAL_LAPS, player.completedLaps)} COMPLETE`, 1.8);
      if (player.completedLaps >= TOTAL_LAPS) finishRace();
    }

    previousProgress = player.progress;
  }

  function updateAI(delta) {
    aiCars.forEach((car) => {
      const pace = car.targetSpeed * car.skill + Math.sin(raceTime * 0.7 + car.phase) * 7;
      car.speed += (pace - car.speed) * Math.min(1, delta * 1.4);
      car.distance += (car.speed / trackLength) * delta;
      car.progress = wrap01(car.distance);
      const point = getTrackPoint(car.distance);
      car.x = point.x + point.normal.x * car.lane;
      car.y = point.y + point.normal.y * car.lane;
      car.angle = point.angle;
    });

    for (const car of aiCars) {
      const distance = Math.hypot(player.x - car.x, player.y - car.y);
      if (distance < 36) {
        player.speed *= 0.86;
        car.distance -= 0.0007;
      }
    }
  }

  function spawnParticle(x, y, angle, color, boost = false) {
    const backwards = angle + Math.PI;
    particles.push({
      x,
      y,
      vx: Math.cos(backwards) * (boost ? 135 : 60) + (Math.random() - 0.5) * 24,
      vy: Math.sin(backwards) * (boost ? 135 : 60) + (Math.random() - 0.5) * 24,
      life: boost ? 0.32 + Math.random() * 0.18 : 0.22 + Math.random() * 0.13,
      maxLife: boost ? 0.5 : 0.35,
      size: boost ? 4 + Math.random() * 5 : 2 + Math.random() * 3,
      color,
    });
    if (particles.length > 260) particles.splice(0, particles.length - 260);
  }

  function updateParticles(delta) {
    for (let index = particles.length - 1; index >= 0; index -= 1) {
      const particle = particles[index];
      particle.life -= delta;
      if (particle.life <= 0) {
        particles.splice(index, 1);
        continue;
      }
      particle.x += particle.vx * delta;
      particle.y += particle.vy * delta;
      particle.vx *= 0.94;
      particle.vy *= 0.94;
    }

    if (gameState === "racing") {
      exhaustTimer -= delta;
      if (exhaustTimer <= 0) {
        const back = player.angle + Math.PI;
        const offset = player.boosting ? 18 : 14;
        spawnParticle(player.x + Math.cos(back) * offset, player.y + Math.sin(back) * offset, player.angle, player.boosting ? "#f4c968" : "#8a9c99", player.boosting);
        if (player.boosting) {
          spawnParticle(player.x + Math.cos(back) * 21 + (Math.random() - 0.5) * 8, player.y + Math.sin(back) * 21 + (Math.random() - 0.5) * 8, player.angle, "#f25d4c", true);
        }
        exhaustTimer = player.boosting ? 0.025 : 0.1;
      }
    }

    if (eventMessageTimer > 0) eventMessageTimer -= delta;
  }

  function updateCamera(delta) {
    const follow = gameState === "menu" ? 3.2 : 5.4;
    camera.x += (player.x - camera.x) * Math.min(1, delta * follow);
    camera.y += (player.y - camera.y) * Math.min(1, delta * follow);
  }

  function getStandings() {
    const drivers = [
      {
        id: "player",
        name: "YOU",
        color: "#f4c968",
        distance: player.distance,
        progress: player.progress,
        completedLaps: player.completedLaps,
        speed: player.speed,
      },
      ...aiCars.map((car) => ({
        id: car.name,
        name: car.name,
        color: car.color,
        distance: car.distance,
        progress: car.progress,
        completedLaps: Math.max(0, Math.floor(car.distance)),
        speed: car.speed,
      })),
    ];
    return drivers.sort((first, second) => second.distance - first.distance);
  }

  function displayLap(completedLaps) {
    return String(clamp(Math.floor(completedLaps) + 1, 1, TOTAL_LAPS)).padStart(2, "0");
  }

  function updateLeaderboard() {
    const standings = getStandings();
    const rows = standings.map((driver, index) => {
      const isPlayer = driver.id === "player";
      return `<div class="leader-row${isPlayer ? " is-player" : ""}"><span class="leader-position">${String(index + 1).padStart(2, "0")}</span><span class="driver-name"><i class="driver-dot" style="--driver-color: ${driver.color}"></i>${driver.name}</span><span class="driver-lap">L${displayLap(driver.completedLaps)}</span></div>`;
    }).join("");
    refs.leaderboardRows.innerHTML = rows;
    refs.leaderLap.textContent = displayLap(player.completedLaps);
  }

  function updateHUD() {
    const standings = getStandings();
    const position = standings.findIndex((driver) => driver.id === "player") + 1;
    const speed = Math.round(player.speed * 0.72);
    const sector = clamp(Math.floor(player.progress * 4) + 1, 1, 4);
    const gauge = clamp(player.speed / 405, 0, 1) * 280;

    refs.lapValue.innerHTML = `${displayLap(player.completedLaps)} <em>/ 03</em>`;
    refs.positionValue.innerHTML = `${String(position).padStart(2, "0")} <em>/ 06</em>`;
    refs.timerValue.textContent = formatTime(raceTime);
    refs.speedValue.textContent = String(speed).padStart(3, "0");
    refs.gaugeSpeed.textContent = String(speed).padStart(3, "0");
    refs.speedGauge.style.setProperty("--gauge", `${gauge}deg`);
    refs.nitroValue.textContent = `${Math.round(player.nitro)}%`;
    refs.nitroFill.style.width = `${player.nitro}%`;
    refs.sectorValue.textContent = String(sector).padStart(2, "0");
    refs.telemetrySector.textContent = `${String(sector).padStart(2, "0")} / 04`;
    refs.throttleValue.textContent = `${player.throttle * 100}%`;
    refs.throttleFill.style.width = `${player.throttle * 100}%`;
    refs.gripValue.textContent = `${Math.round(player.grip)}%`;
    refs.gripFill.style.width = `${player.grip}%`;
    refs.bestLapValue.textContent = formatShortTime(bestLap);

    leaderboardTimer -= 1 / 60;
    if (leaderboardTimer <= 0) {
      updateLeaderboard();
      leaderboardTimer = 0.16;
    }
  }

  function drawPath() {
    ctx.beginPath();
    ctx.moveTo(trackPoints[0].x, trackPoints[0].y);
    for (let index = 1; index < trackPoints.length; index += 1) {
      ctx.lineTo(trackPoints[index].x, trackPoints[index].y);
    }
    ctx.closePath();
  }

  function strokeTrack(color, width, dash = [], alpha = 1) {
    ctx.save();
    ctx.globalAlpha = alpha;
    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    ctx.setLineDash(dash);
    ctx.strokeStyle = color;
    ctx.lineWidth = width;
    drawPath();
    ctx.stroke();
    ctx.restore();
  }

  function drawWorldGround() {
    ctx.fillStyle = "#0d1718";
    ctx.fillRect(-1000, -800, 3800, 3000);

    const left = Math.floor((camera.x - 1000) / 100) * 100;
    const right = camera.x + 1000;
    const top = Math.floor((camera.y - 700) / 100) * 100;
    const bottom = camera.y + 700;
    ctx.save();
    ctx.lineWidth = 1;
    ctx.strokeStyle = "rgba(104, 163, 151, 0.07)";
    for (let x = left; x <= right; x += 100) {
      ctx.beginPath();
      ctx.moveTo(x, top);
      ctx.lineTo(x, bottom);
      ctx.stroke();
    }
    for (let y = top; y <= bottom; y += 100) {
      ctx.beginPath();
      ctx.moveTo(left, y);
      ctx.lineTo(right, y);
      ctx.stroke();
    }
    ctx.strokeStyle = "rgba(244, 201, 104, 0.04)";
    for (let x = left; x <= right; x += 500) {
      ctx.beginPath();
      ctx.moveTo(x, top);
      ctx.lineTo(x, bottom);
      ctx.stroke();
    }
    ctx.restore();
  }

  function drawTree(item) {
    const size = 26 * item.size;
    ctx.save();
    ctx.translate(item.x, item.y);
    ctx.rotate(item.rotation);
    ctx.fillStyle = "rgba(2, 6, 8, 0.42)";
    ctx.beginPath();
    ctx.ellipse(4, 8, size * 0.8, size * 0.31, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = "#102b2d";
    ctx.beginPath();
    ctx.arc(0, 0, size, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = item.hue > 0.5 ? "#1c5551" : "#20463e";
    ctx.beginPath();
    ctx.arc(-size * 0.18, -size * 0.25, size * 0.69, 0, Math.PI * 2);
    ctx.fill();
    ctx.fillStyle = item.hue > 0.5 ? "rgba(109, 216, 220, 0.38)" : "rgba(152, 211, 155, 0.28)";
    ctx.beginPath();
    ctx.arc(-size * 0.38, -size * 0.48, size * 0.2, 0, Math.PI * 2);
    ctx.fill();
    ctx.restore();
  }

  function drawBlock(item) {
    const width = 32 * item.size;
    const height = 25 * item.size;
    ctx.save();
    ctx.translate(item.x, item.y);
    ctx.rotate(item.rotation * 0.25);
    ctx.fillStyle = "rgba(2, 6, 8, 0.5)";
    ctx.fillRect(-width * 0.45 + 5, -height * 0.45 + 7, width, height);
    ctx.fillStyle = item.hue > 0.5 ? "#1b3034" : "#262e36";
    ctx.strokeStyle = "rgba(109, 216, 220, 0.18)";
    ctx.lineWidth = 1.5;
    ctx.fillRect(-width / 2, -height / 2, width, height);
    ctx.strokeRect(-width / 2, -height / 2, width, height);
    ctx.fillStyle = item.hue > 0.5 ? "rgba(244, 201, 104, 0.48)" : "rgba(109, 216, 220, 0.42)";
    for (let x = -width / 2 + 7; x < width / 2 - 4; x += 9) {
      ctx.fillRect(x, -height / 2 + 6, 3, 3);
      ctx.fillRect(x, -height / 2 + 14, 3, 3);
    }
    ctx.restore();
  }

  function drawLight(item) {
    const height = 29 * item.size;
    ctx.save();
    ctx.translate(item.x, item.y);
    ctx.strokeStyle = "#40545a";
    ctx.lineWidth = 2;
    ctx.beginPath();
    ctx.moveTo(0, 10);
    ctx.lineTo(0, -height);
    ctx.stroke();
    ctx.fillStyle = item.hue > 0.5 ? "#f4c968" : "#6dd8dc";
    ctx.shadowColor = ctx.fillStyle;
    ctx.shadowBlur = 12;
    ctx.beginPath();
    ctx.arc(0, -height, 3.4, 0, Math.PI * 2);
    ctx.fill();
    ctx.shadowBlur = 0;
    ctx.restore();
  }

  function drawSign(item) {
    const width = 32 * item.size;
    const height = 19 * item.size;
    ctx.save();
    ctx.translate(item.x, item.y);
    ctx.rotate(item.rotation * 0.1);
    ctx.fillStyle = "#2a3439";
    ctx.fillRect(-1.5, -1, 3, 17 * item.size);
    ctx.fillStyle = item.hue > 0.5 ? "#f25d4c" : "#6dd8dc";
    ctx.shadowColor = ctx.fillStyle;
    ctx.shadowBlur = 8;
    ctx.fillRect(-width / 2, -height, width, height);
    ctx.shadowBlur = 0;
    ctx.fillStyle = "#10181b";
    ctx.font = `${Math.max(7, Math.round(7 * item.size))}px 'DM Mono'`;
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.fillText(item.hue > 0.5 ? "PULSE" : "04", 0, -height / 2);
    ctx.restore();
  }

  function drawScenery() {
    scenery.forEach((item) => {
      if (Math.abs(item.x - camera.x) > 850 || Math.abs(item.y - camera.y) > 650) return;
      if (item.type === "tree") drawTree(item);
      else if (item.type === "block") drawBlock(item);
      else if (item.type === "light") drawLight(item);
      else drawSign(item);
    });
  }

  function drawBoostPad(progress, color) {
    const point = getTrackPoint(progress);
    ctx.save();
    ctx.translate(point.x, point.y);
    ctx.rotate(point.angle);
    ctx.globalAlpha = 0.78;
    ctx.shadowColor = color;
    ctx.shadowBlur = 12;
    for (let x = -18; x <= 18; x += 9) {
      ctx.fillStyle = color;
      ctx.fillRect(x - 2, -ROAD_HALF + 17, 4, ROAD_WIDTH - 34);
    }
    ctx.shadowBlur = 0;
    ctx.restore();
  }

  function drawStartLine() {
    const point = getTrackPoint(0);
    ctx.save();
    ctx.translate(point.x, point.y);
    ctx.rotate(point.angle);
    const squareSize = 10;
    for (let row = 0; row < 10; row += 1) {
      for (let column = 0; column < 2; column += 1) {
        ctx.fillStyle = (row + column) % 2 === 0 ? "#f4eee1" : "#172026";
        ctx.fillRect(-squareSize + column * squareSize, -ROAD_HALF + row * (ROAD_WIDTH / 10), squareSize, ROAD_WIDTH / 10 + 1);
      }
    }
    ctx.restore();
  }

  function drawTrack() {
    ctx.save();
    ctx.shadowColor = "rgba(0, 0, 0, 0.55)";
    ctx.shadowBlur = 25;
    strokeTrack("rgba(0, 0, 0, 0.65)", ROAD_WIDTH + 50);
    ctx.shadowBlur = 0;
    strokeTrack("#c3c1b8", ROAD_WIDTH + 25);
    strokeTrack("#ef5a4a", ROAD_WIDTH + 25, [27, 27]);
    strokeTrack("#171f26", ROAD_WIDTH);
    strokeTrack("#242d35", ROAD_WIDTH - 13);
    strokeTrack("rgba(107, 147, 143, 0.15)", ROAD_WIDTH - 35);
    strokeTrack("rgba(246, 207, 120, 0.82)", 3.5, [30, 33]);
    ctx.restore();

    drawBoostPad(0.23, "#6dd8dc");
    drawBoostPad(0.52, "#f4c968");
    drawBoostPad(0.78, "#6dd8dc");
    drawStartLine();
  }

  function drawParticles() {
    particles.forEach((particle) => {
      const opacity = clamp(particle.life / particle.maxLife, 0, 1);
      ctx.save();
      ctx.globalAlpha = opacity * 0.82;
      ctx.fillStyle = particle.color;
      ctx.shadowColor = particle.color;
      ctx.shadowBlur = particle.size * 2.2;
      ctx.beginPath();
      ctx.arc(particle.x, particle.y, particle.size * opacity, 0, Math.PI * 2);
      ctx.fill();
      ctx.restore();
    });
  }

  function drawCar(car, isPlayer = false) {
    const length = isPlayer ? 54 : 47;
    const width = isPlayer ? 29 : 25;
    const bodyColor = isPlayer ? "#f4c968" : car.color;

    ctx.save();
    ctx.translate(car.x, car.y);
    ctx.rotate(car.angle);

    if (isPlayer && car.boosting) {
      ctx.save();
      ctx.globalAlpha = 0.5;
      ctx.fillStyle = "#f4c968";
      ctx.shadowColor = "#f25d4c";
      ctx.shadowBlur = 24;
      ctx.beginPath();
      ctx.moveTo(-length * 0.5, -7);
      ctx.lineTo(-length * 0.5 - 31 - Math.random() * 10, 0);
      ctx.lineTo(-length * 0.5, 7);
      ctx.closePath();
      ctx.fill();
      ctx.restore();
    }

    ctx.fillStyle = "rgba(1, 4, 5, 0.62)";
    ctx.beginPath();
    ctx.ellipse(-2, 8, length * 0.63, width * 0.75, 0, 0, Math.PI * 2);
    ctx.fill();

    ctx.fillStyle = "#090d10";
    ctx.fillRect(-length * 0.27, -width * 0.69, length * 0.27, 6);
    ctx.fillRect(-length * 0.27, width * 0.42, length * 0.27, 6);

    ctx.save();
    ctx.shadowColor = bodyColor;
    ctx.shadowBlur = isPlayer ? 13 : 7;
    ctx.fillStyle = bodyColor;
    ctx.strokeStyle = isPlayer ? "#fff0b8" : "rgba(255,255,255,0.5)";
    ctx.lineWidth = isPlayer ? 1.3 : 1;
    ctx.beginPath();
    ctx.moveTo(length * 0.52, 0);
    ctx.lineTo(length * 0.31, -width * 0.48);
    ctx.lineTo(-length * 0.22, -width * 0.54);
    ctx.lineTo(-length * 0.5, -width * 0.3);
    ctx.lineTo(-length * 0.53, width * 0.3);
    ctx.lineTo(-length * 0.22, width * 0.54);
    ctx.lineTo(length * 0.31, width * 0.48);
    ctx.closePath();
    ctx.fill();
    ctx.stroke();
    ctx.restore();

    ctx.fillStyle = isPlayer ? "#25353a" : "#17282d";
    ctx.beginPath();
    ctx.moveTo(length * 0.18, -width * 0.35);
    ctx.lineTo(length * 0.05, -width * 0.22);
    ctx.lineTo(-length * 0.22, -width * 0.22);
    ctx.lineTo(-length * 0.29, 0);
    ctx.lineTo(-length * 0.22, width * 0.22);
    ctx.lineTo(length * 0.05, width * 0.22);
    ctx.lineTo(length * 0.18, width * 0.35);
    ctx.closePath();
    ctx.fill();
    ctx.strokeStyle = "rgba(221, 244, 236, 0.34)";
    ctx.lineWidth = 0.8;
    ctx.stroke();

    ctx.fillStyle = "rgba(234, 249, 242, 0.34)";
    ctx.beginPath();
    ctx.moveTo(length * 0.1, -width * 0.29);
    ctx.lineTo(length * 0.03, -width * 0.18);
    ctx.lineTo(-length * 0.18, -width * 0.18);
    ctx.lineTo(-length * 0.2, -width * 0.28);
    ctx.closePath();
    ctx.fill();

    ctx.fillStyle = "rgba(10, 14, 16, 0.67)";
    ctx.fillRect(-length * 0.34, -width * 0.43, length * 0.09, width * 0.86);
    ctx.fillStyle = "rgba(255, 242, 183, 0.7)";
    ctx.fillRect(length * 0.36, -width * 0.31, 5, 4);
    ctx.fillRect(length * 0.36, width * 0.17, 5, 4);
    ctx.fillStyle = "#ed5147";
    ctx.fillRect(-length * 0.47, -width * 0.25, 4, 4);
    ctx.fillRect(-length * 0.47, width * 0.07, 4, 4);

    if (isPlayer) {
      ctx.fillStyle = "rgba(255, 249, 215, 0.78)";
      ctx.fillRect(-length * 0.08, -1.3, length * 0.34, 2.6);
    }

    ctx.restore();
  }

  function drawWorldLabel() {
    const centerX = 1060;
    const centerY = 760;
    ctx.save();
    ctx.globalAlpha = 0.23;
    ctx.fillStyle = "#6dd8dc";
    ctx.font = "500 24px 'DM Mono'";
    ctx.letterSpacing = "5px";
    ctx.textAlign = "center";
    ctx.fillText("PULSE CITY", centerX, centerY - 12);
    ctx.fillStyle = "#f4c968";
    ctx.font = "9px 'DM Mono'";
    ctx.fillText("NIGHT SHIFT / 04", centerX, centerY + 13);
    ctx.restore();
  }

  function drawWorld() {
    drawWorldGround();
    drawScenery();
    drawWorldLabel();
    drawTrack();
    drawParticles();
    aiCars.forEach((car) => drawCar(car));
    drawCar(player, true);
  }

  function drawBackdrop() {
    const gradient = ctx.createLinearGradient(0, 0, 0, HEIGHT);
    gradient.addColorStop(0, "#0b161a");
    gradient.addColorStop(1, "#081013");
    ctx.fillStyle = gradient;
    ctx.fillRect(0, 0, WIDTH, HEIGHT);

    ctx.save();
    ctx.globalAlpha = 0.5;
    ctx.fillStyle = "#6dd8dc";
    for (let index = 0; index < 38; index += 1) {
      const x = (index * 83 + 27) % WIDTH;
      const y = (index * 47 + 19) % HEIGHT;
      const radius = index % 5 === 0 ? 1.5 : 0.7;
      ctx.beginPath();
      ctx.arc(x, y, radius, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.restore();
  }

  function drawBoostStreaks() {
    if (!player.boosting) return;
    ctx.save();
    ctx.globalAlpha = 0.4;
    for (let index = 0; index < 13; index += 1) {
      const y = (index * 49 + raceTime * 300) % (HEIGHT + 80) - 40;
      const length = 26 + (index % 4) * 15;
      ctx.strokeStyle = index % 3 === 0 ? "#f25d4c" : "#f4c968";
      ctx.lineWidth = index % 3 === 0 ? 2 : 1;
      ctx.beginPath();
      ctx.moveTo(0, y);
      ctx.lineTo(length, y - 13);
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(WIDTH, HEIGHT - y);
      ctx.lineTo(WIDTH - length, HEIGHT - y - 13);
      ctx.stroke();
    }
    ctx.restore();
  }

  function drawVignette() {
    const vignette = ctx.createRadialGradient(WIDTH / 2, HEIGHT / 2, HEIGHT * 0.2, WIDTH / 2, HEIGHT / 2, WIDTH * 0.72);
    vignette.addColorStop(0, "rgba(0, 0, 0, 0)");
    vignette.addColorStop(0.72, "rgba(0, 0, 0, 0.05)");
    vignette.addColorStop(1, "rgba(0, 0, 0, 0.48)");
    ctx.fillStyle = vignette;
    ctx.fillRect(0, 0, WIDTH, HEIGHT);
  }

  function drawEventMessage() {
    if (eventMessageTimer <= 0 || gameState === "menu") return;
    const alpha = clamp(Math.min(eventMessageTimer * 2, 1), 0, 1);
    ctx.save();
    ctx.globalAlpha = alpha * 0.85;
    ctx.fillStyle = "rgba(9, 15, 18, 0.75)";
    ctx.fillRect(WIDTH / 2 - 82, 74, 164, 24);
    ctx.fillStyle = "#f4c968";
    ctx.font = "9px 'DM Mono'";
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.fillText(eventMessage, WIDTH / 2, 86);
    ctx.restore();
  }

  function render() {
    ctx.setTransform(devicePixelRatio, 0, 0, devicePixelRatio, 0, 0);
    ctx.clearRect(0, 0, WIDTH, HEIGHT);
    drawBackdrop();

    const zoom = clamp(0.73 - player.speed / 2200, 0.57, 0.73);
    ctx.save();
    ctx.translate(WIDTH / 2 - camera.x * zoom, HEIGHT / 2 - camera.y * zoom);
    ctx.scale(zoom, zoom);
    drawWorld();
    ctx.restore();

    drawBoostStreaks();
    drawEventMessage();
    drawVignette();
  }

  function update(delta) {
    if (gameState === "countdown") {
      countdown -= delta;
      if (countdown <= 0) {
        countdown = 0;
        gameState = "racing";
        hideOverlay();
        setEventMessage("GO", 1.1);
      } else {
        refs.overlayTitle.textContent = String(Math.max(1, Math.ceil(countdown)));
      }
    } else if (gameState === "racing") {
      raceTime += delta;
      updatePlayer(delta);
      if (gameState === "racing") updateAI(delta);
    }

    updateParticles(delta);
    updateCamera(delta);
    updateHUD();
  }

  function resizeCanvas() {
    devicePixelRatio = Math.min(window.devicePixelRatio || 1, 2);
    canvas.width = WIDTH * devicePixelRatio;
    canvas.height = HEIGHT * devicePixelRatio;
    canvas.style.aspectRatio = `${WIDTH} / ${HEIGHT}`;
  }

  function handleKeyDown(event) {
    const gameKeyCodes = ["ArrowUp", "ArrowDown", "ArrowLeft", "ArrowRight", "KeyW", "KeyA", "KeyS", "KeyD", "Space", "ShiftLeft", "ShiftRight"];
    if (gameKeyCodes.includes(event.code)) event.preventDefault();
    keys.add(event.code);

    if (event.repeat) return;
    if (event.code === "KeyP" || event.code === "Escape") togglePause();
    if (event.code === "KeyR") startRace();
    if (gameState === "menu" && event.code === "Enter") startRace();
  }

  function handleKeyUp(event) {
    keys.delete(event.code);
  }

  function setTouchControl(button, active) {
    const control = button.dataset.control;
    if (!control) return;
    if (active) {
      touchControls.add(control);
      button.classList.add("pressed");
    } else {
      touchControls.delete(control);
      button.classList.remove("pressed");
    }
  }

  document.querySelectorAll("[data-control]").forEach((button) => {
    button.addEventListener("pointerdown", (event) => {
      event.preventDefault();
      button.setPointerCapture?.(event.pointerId);
      setTouchControl(button, true);
    });
    ["pointerup", "pointercancel", "pointerleave"].forEach((eventName) => {
      button.addEventListener(eventName, (event) => {
        event.preventDefault();
        setTouchControl(button, false);
      });
    });
  });

  refs.overlayPrimary.addEventListener("click", () => {
    if (gameState === "paused") {
      gameState = "racing";
      hideOverlay();
    } else {
      startRace();
    }
  });

  refs.overlaySecondary.addEventListener("click", () => {
    if (gameState === "menu") {
      if (refs.overlaySecondary.textContent === "How to drive") showHelpOverlay();
      else showStartOverlay();
    } else if (gameState === "paused" || gameState === "finished") {
      returnToGrid();
    }
  });

  refs.pauseButton.addEventListener("click", togglePause);
  refs.headerRestart.addEventListener("click", startRace);
  window.addEventListener("keydown", handleKeyDown, { passive: false });
  window.addEventListener("keyup", handleKeyUp);
  window.addEventListener("blur", () => {
    keys.clear();
    touchControls.clear();
    document.querySelectorAll(".touch-button.pressed").forEach((button) => button.classList.remove("pressed"));
  });
  window.addEventListener("resize", resizeCanvas);

  resetVehicles();
  resizeCanvas();
  showStartOverlay();
  updateLeaderboard();
  updateHUD();

  let lastFrame = performance.now();
  function frame(now) {
    const delta = Math.min(0.034, Math.max(0, (now - lastFrame) / 1000));
    lastFrame = now;
    update(delta);
    render();
    requestAnimationFrame(frame);
  }

  requestAnimationFrame(frame);
})();
