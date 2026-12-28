// ==UserScript==
// @name         Infinite Craft Random Pair Automator (V11.6 - Fast Empty Check + Test Retry)
// @namespace    local.infinitecraft.randompair
// @version      2.9.6
// @description  V11-based canvas automator. Verifies an already-empty canvas quickly and retries Test 1 pair until a real game response is received or Stop is pressed.
// @match        https://neal.fun/infinite-craft/*
// @run-at       document-idle
// @grant        none
// ==/UserScript==

(() => {
  'use strict';

  const PANEL_ID = 'ic-random-pair-automator';
  const ITEM_SELECTOR = '.sidebar-inner .item';
  const CANVAS_SELECTOR = '.container.infinite-craft';
  const CLEAR_SELECTOR = '.clear';
  const API_FRAGMENT = '/api/infinite-craft/pair';
  const RESULT_TIMEOUT_MS = 5000;
  // Turbo timings: short input delays, then wait for real game/API state instead of fixed long pauses.
  const DRAG_START_MS = 35;
  const DRAG_STEP_MS = 7;
  const DRAG_STEPS = 12;
  const DROP_SETTLE_MS = 90;
  const RESULT_POLL_MS = 25;
  // Clear loop: repeatedly click Clear, handle its confirmation, and inspect the board.
  // The short per-attempt windows prevent one failed click from causing a long wait.
  // There is no retry limit; the next drag remains locked until the canvas is truly empty.
  const CLEAR_CONFIRM_TIMEOUT_MS = 1200;
  const CLEAR_EMPTY_STABLE_MS = 150;
  const CLEAR_POLL_MS = 100;
  const CLEAR_ACTION_CHECK_MS = 900;
  const CLEAR_RETRY_PAUSE_MS = 150;
  const sleep = ms => new Promise(resolve => setTimeout(resolve, ms));

  // Replace an earlier copy of this panel if one is still on the page.
  document.getElementById(PANEL_ID)?.remove();

  const panel = document.createElement('section');
  panel.id = PANEL_ID;
  panel.innerHTML = `
    <div class="icra-head">
      <strong>♾️ Random Pair Automator</strong>
      <button id="icra-hide" type="button" title="Collapse">−</button>
    </div>
    <div class="icra-body">
      <div class="icra-buttons">
        <button id="icra-test" type="button">▷ Test 1 pair</button>
        <button id="icra-start" type="button">▶ Start</button>
        <button id="icra-stop" type="button" disabled>■ Stop</button>
      </div>
      <div id="icra-status">Checking the Random sidebar…</div>
      <div class="icra-stats">
        <span>Attempts: <b id="icra-attempts">0</b></span>
        <span>Results: <b id="icra-results">0</b></span>
        <span>Nothing: <b id="icra-nothing">0</b></span>
        <span>Recoveries: <b id="icra-recoveries">0</b></span>
        <span>New items: <b id="icra-new-items">0</b></span>
        <span>New discoveries: <b id="icra-new-discoveries">0</b></span>
      </div>
      <div class="icra-progress">Sidebar position: <b id="icra-position">0</b></div>
      <div class="icra-note">“New items” = items not in your collection when this page loaded. “New discoveries” = worldwide First Discoveries marked by the game. On every Start or Test, it clicks the current Length/Emoji/Name/Time sort-label button to open the sort menu, selects Random, verifies the setting, verifies the canvas is empty, then begins with the first two items in the Random list. Continuous Start keeps retrying setup and recovery until you press Stop; Test 1 pair retries the first pair after a temporary drag/API failure until Infinite Craft returns a readable result or you press Stop. When a Nothing result or error occurs, it repeatedly clicks Clear, confirms Yes as soon as it appears, and checks the visible canvas every 100 ms. If blocks remain after each clear action, it clicks Clear again immediately. It retries indefinitely until the board stays visibly empty for 0.15 seconds; no next drag can begin while blocks remain. It never clears saved discoveries. Use Stop to interrupt the retry loop.</div>
    </div>`;

  const style = document.createElement('style');
  style.textContent = `
    #${PANEL_ID}{position:fixed;z-index:999999;top:16px;left:16px;width:330px;background:#171923;color:#f5f6fa;border:1px solid #555b70;border-radius:10px;box-shadow:0 5px 24px #0005;font:13px/1.4 system-ui,sans-serif}
    #${PANEL_ID} .icra-head{display:flex;align-items:center;justify-content:space-between;padding:9px 11px;background:#252a3a;border-radius:10px 10px 0 0}
    #${PANEL_ID} button{cursor:pointer;border:0;border-radius:6px;padding:7px 9px;font-weight:650}
    #${PANEL_ID} button:disabled{opacity:.45;cursor:not-allowed}
    #${PANEL_ID} #icra-hide{background:transparent;color:white;padding:2px 7px;font-size:18px}
    #${PANEL_ID} .icra-body{padding:10px 11px}
    #${PANEL_ID} .icra-buttons{display:flex;gap:6px;margin-bottom:9px;flex-wrap:wrap}
    #${PANEL_ID} #icra-test{background:#d9e6ff;color:#10203e}
    #${PANEL_ID} #icra-start{background:#88d498;color:#102016}
    #${PANEL_ID} #icra-stop{background:#f08a8a;color:#2b1010}
    #${PANEL_ID} #icra-status{min-height:34px;padding:7px 8px;background:#252a3a;border-radius:6px;overflow-wrap:anywhere}
    #${PANEL_ID} .icra-stats{display:grid;grid-template-columns:1fr 1fr 1fr;gap:5px;margin-top:9px;font-size:11px;color:#d5d8e2}
    #${PANEL_ID} .icra-stats span{background:#252a3a;padding:6px;border-radius:5px}
    #${PANEL_ID} .icra-progress{margin-top:7px;color:#d5d8e2;font-size:11px}
    #${PANEL_ID} .icra-note{margin-top:9px;color:#b8bdcc;font-size:11px}
  `;
  document.head.appendChild(style);
  document.body.appendChild(panel);

  const $ = id => document.getElementById(id);
  let running = false;
  let stopRequested = false;
  let attempts = 0;
  let results = 0;
  let nothingCount = 0;
  let recoveryCount = 0;
  let newItemsCount = 0;
  let newDiscoveriesCount = 0;
  // Snapshot the player's existing items so a result can be classified as new-to-you.
  const knownItemNames = new Set();
  let itemBaselineSource = 'not loaded';
  let itemBaselineReady = false;
  let cursor = 0;
  let carriedText = null;
  let priorTop = null;
  let activeToken = 0;
  let tokenCounter = 0;
  let lastAttemptHadReadableResponse = false;
  let lastAttemptIssue = '';
  const captured = new Map();
  let originalFetch = null;
  let wrappedFetch = null;
  let originalXhrOpen = null;
  let originalXhrSend = null;
  let wrappedXhrOpen = null;
  let wrappedXhrSend = null;

  function setStatus(message) {
    const node = $('icra-status');
    if (node) node.textContent = message;
  }

  function updateStats() {
    $('icra-attempts').textContent = String(attempts);
    $('icra-results').textContent = String(results);
    $('icra-nothing').textContent = String(nothingCount);
    $('icra-recoveries').textContent = String(recoveryCount);
    $('icra-new-items').textContent = String(newItemsCount);
    $('icra-new-discoveries').textContent = String(newDiscoveriesCount);
    $('icra-position').textContent = String(cursor);
  }

  function itemName(item) {
    return (item?.dataset?.itemText || item?.getAttribute?.('data-item-text') || item?.textContent || '')
      .replace(/\s+/g, ' ').trim();
  }

  function getSidebarItems() {
    const items = Array.from(document.querySelectorAll(ITEM_SELECTOR));
    return items.filter(el => itemName(el).length > 0);
  }


  function sortText(el) {
    if (!el) return '';
    const parts = [
      el.innerText || el.textContent || '',
      el.getAttribute?.('aria-label') || '',
      el.getAttribute?.('title') || '',
      ...Array.from(el.querySelectorAll?.('img[alt]') || []).map(img => img.alt || '')
    ];
    return parts.join(' ').replace(/\s+/g, ' ').trim().toLowerCase();
  }

  function isVisibleUiElement(el) {
    if (!el || !el.isConnected || el.getClientRects().length === 0) return false;
    const cs = getComputedStyle(el);
    return cs.display !== 'none' && cs.visibility !== 'hidden' && Number.parseFloat(cs.opacity || '1') > 0.01;
  }

  const SORT_LABELS = new Set(['length', 'emoji', 'name', 'time', 'random']);

  function visibleSortLabel(el) {
    if (!el) return '';
    // Use the visible label only. Avoid parent containers whose text may also
    // include hidden menu choices or the adjacent direction-arrow button.
    const raw = (el.innerText || el.textContent || '').replace(/\s+/g, ' ').trim().toLowerCase();
    const match = raw.match(/^(length|emoji|name|time|random)(?:\s|$)/);
    return match ? match[1] : (SORT_LABELS.has(raw) ? raw : '');
  }

  function getSortControl() {
    // The game opens the sorting menu when the *label button* (Length, Emoji,
    // Name, or Time) is clicked. The small adjacent arrow is not the menu trigger.
    const wrappers = Array.from(document.querySelectorAll('.sidebar-sorting-item'))
      .filter(el => !el.classList.contains('sidebar-discoveries') && isVisibleUiElement(el));
    const scopes = wrappers.length ? wrappers : [
      document.querySelector('.sidebar-inner'),
      document.querySelector('.sidebar-sort')
    ].filter(Boolean);

    for (const scope of scopes) {
      const interactives = Array.from(scope.querySelectorAll('button,[role="button"]'))
        .filter(isVisibleUiElement);
      const labelButton = interactives.find(el => !!visibleSortLabel(el));
      if (labelButton) return labelButton;

      // Some layouts render the label as a div/span with the click handler on
      // that element itself rather than a native button.
      const labelNode = Array.from(scope.querySelectorAll('div,span'))
        .filter(isVisibleUiElement)
        .find(el => !!visibleSortLabel(el) && !Array.from(el.children).some(child => !!visibleSortLabel(child)));
      if (labelNode) {
        const clickable = labelNode.closest('button,[role="button"]');
        return clickable || labelNode;
      }

      if (visibleSortLabel(scope)) return scope;
    }

    // Last-resort page-wide lookup, restricted to visible sort-label text in
    // the lower-right sidebar area to avoid matching unrelated page controls.
    return Array.from(document.querySelectorAll('button,[role="button"],div,span'))
      .filter(el => isVisibleUiElement(el) && visibleSortLabel(el))
      .filter(el => {
        const r = el.getBoundingClientRect();
        return r.left > window.innerWidth * 0.55 && r.top > window.innerHeight * 0.55;
      })
      .sort((a, b) => a.querySelectorAll('*').length - b.querySelectorAll('*').length)[0] || null;
  }

  function sortAlreadyRandom(control) {
    return visibleSortLabel(control) === 'random' || /^random(?:\s|$)/i.test(sortText(control));
  }

  function findRandomSortChoice(control) {
    const selectors = 'button,[role="button"],[role="option"],[role="menuitem"],option,li,a,div,span';
    const candidates = Array.from(document.querySelectorAll(selectors)).filter(el => {
      if (el === control || el.closest(`#${PANEL_ID}`) || !isVisibleUiElement(el)) return false;
      const t = (el.innerText || el.textContent || '').replace(/\s+/g, ' ').trim().toLowerCase();
      return t === 'random' || t === 'sort by random';
    });

    // Prefer an actual menu/button item over a text-only child. Clicking a child
    // still bubbles to the game's delegated listener if the app uses a div menu.
    candidates.sort((a, b) => {
      const rank = el => (/^(BUTTON|A|LI|OPTION)$/.test(el.tagName) || el.getAttribute('role') === 'option' || el.getAttribute('role') === 'menuitem') ? 0 : 1;
      return rank(a) - rank(b) || a.querySelectorAll('*').length - b.querySelectorAll('*').length;
    });
    return candidates[0] || null;
  }

  function setRandomNativeSelect() {
    const selects = Array.from(document.querySelectorAll('.sidebar-controls select,.sidebar-inner select'));
    for (const select of selects) {
      if (!isVisibleUiElement(select)) continue;
      const option = Array.from(select.options || []).find(o => /^(random|sort by random)$/i.test((o.textContent || '').trim()));
      if (!option) continue;
      select.value = option.value;
      select.dispatchEvent(new Event('input', { bubbles: true }));
      select.dispatchEvent(new Event('change', { bubbles: true }));
      return true;
    }
    return false;
  }

  async function ensureRandomSort() {
    // Never give up automatically: keep looking for the sort control, opening its
    // menu, and selecting Random until the game confirms the mode or Stop is pressed.
    let lastStatusAt = 0;
    let lastClickAt = 0;
    let clicks = 0;

    while (!stopRequested) {
      const control = getSortControl();
      if (!control || !isVisibleUiElement(control)) {
        const now = Date.now();
        if (now - lastStatusAt > 1200) {
          setStatus('Waiting for the sidebar sort control. I will keep checking until Random is available…');
          lastStatusAt = now;
        }
        await sleep(300);
        continue;
      }

      if (sortAlreadyRandom(control)) {
        setStatus('Sidebar is sorted by Random. Continuing…');
        return true;
      }

      // Prefer a native select when the current game UI exposes one.
      try {
        if (setRandomNativeSelect()) {
          await sleep(180);
          const updated = getSortControl() || control;
          if (sortAlreadyRandom(updated)) {
            setStatus('Sidebar sort automatically changed to Random.');
            return true;
          }
        }
      } catch (_) {
        // Keep retrying; transient UI changes should not end the run.
      }

      // If the dropdown is already open, choose its Random option.
      const choice = findRandomSortChoice(control);
      if (choice) {
        try {
          choice.click();
          await sleep(250);
          const updated = getSortControl() || control;
          if (sortAlreadyRandom(updated)) {
            setStatus('Sidebar sort automatically changed to Random.');
            return true;
          }
        } catch (_) {
          // The menu may have been rerendered. Try again on the next pass.
        }
      } else if (Date.now() - lastClickAt >= 900) {
        // Open/cycle the sort menu at a measured pace. The loop re-reads the
        // page after each click, so it will not assume the click succeeded.
        try {
          // getSortControl() now returns the actual Length/Emoji/Name/Time
          // label button, not its neighboring arrow. Click that label to open
          // the menu; the next loop pass will locate and click Random.
          const trigger = control;
          trigger.click();
          clicks++;
          lastClickAt = Date.now();
          setStatus(`Opened the ${visibleSortLabel(control) || 'current'} sort button. Looking for Random…`);
        } catch (_) {
          lastClickAt = Date.now();
        }
      }

      const now = Date.now();
      if (now - lastStatusAt > 1500) {
        setStatus(`Clicking the current sort label to open its menu, then choosing Random… (${clicks} attempt(s)).`);
        lastStatusAt = now;
      }
      await sleep(120);
    }
    return false;
  }

  async function waitForGameControls() {
    // A temporary missing canvas or Clear button is not a reason to stop.
    // Wait until the game finishes rendering, unless the user presses Stop.
    let lastStatusAt = 0;
    while (!stopRequested) {
      const canvas = getCanvas();
      const clearButton = document.querySelector(CLEAR_SELECTOR);
      const canvasVisible = canvas && canvas.getClientRects().length > 0;
      const clearVisible = clearButton && clearButton.getClientRects().length > 0;
      if (canvasVisible && clearVisible) return true;

      const now = Date.now();
      if (now - lastStatusAt > 1200) {
        setStatus('Waiting for Infinite Craft to finish loading its canvas and Clear button. I will keep checking…');
        lastStatusAt = now;
      }
      await sleep(300);
    }
    return false;
  }

  function addSavedElementNames(target, value) {
    if (!Array.isArray(value)) return;
    for (const entry of value) {
      const name = typeof entry === 'string'
        ? entry
        : (entry?.text || entry?.name || entry?.itemText || '');
      const clean = String(name).replace(/\s+/g, ' ').trim();
      if (clean) target.add(clean);
    }
  }

  function seedKnownItemNames() {
    let loadedFromStorage = false;
    try {
      const raw = localStorage.getItem('infinite-craft-data');
      if (raw) {
        const saved = JSON.parse(raw);
        const before = knownItemNames.size;
        addSavedElementNames(knownItemNames, saved?.elements);
        addSavedElementNames(knownItemNames, saved?.items);
        loadedFromStorage = knownItemNames.size > before && knownItemNames.size > 0;
      }
    } catch (error) {
      console.warn('[Infinite Craft Random Pair Automator] Could not read saved item data:', error);
    }

    // The rendered sidebar is a fallback in case the game's storage format changes.
    if (!loadedFromStorage && knownItemNames.size === 0) {
      for (const item of getSidebarItems()) {
        const name = itemName(item);
        if (name) knownItemNames.add(name);
      }
      if (knownItemNames.size) itemBaselineSource = 'sidebar';
    } else if (loadedFromStorage) {
      itemBaselineSource = 'saved game data';
    }
    itemBaselineReady = knownItemNames.size > 0;
    return knownItemNames.size;
  }

  function getCanvas() {
    return document.querySelector(CANVAS_SELECTOR);
  }

  // Infinite Craft can leave old .instance nodes in the DOM after Clear.
  // Count only elements that are actually rendered inside the visible play area.
  function isVisibleCanvasInstance(el, canvas) {
    if (!el || !canvas || !el.isConnected) return false;

    // A node hidden by itself or any ancestor is not a live canvas block.
    let node = el;
    while (node && node !== canvas.parentElement) {
      const style = window.getComputedStyle(node);
      if (style.display === 'none' || style.visibility === 'hidden' || style.visibility === 'collapse') {
        return false;
      }
      const opacity = Number.parseFloat(style.opacity);
      if (Number.isFinite(opacity) && opacity <= 0.01) return false;
      if (node === canvas) break;
      node = node.parentElement;
    }

    if (el.getClientRects().length === 0) return false;
    const blockRect = el.getBoundingClientRect();
    const canvasRect = canvas.getBoundingClientRect();
    if (blockRect.width <= 2 || blockRect.height <= 2 || canvasRect.width <= 2 || canvasRect.height <= 2) {
      return false;
    }

    // Ignore stale nodes positioned outside the actual play area.
    const overlapWidth = Math.min(blockRect.right, canvasRect.right) - Math.max(blockRect.left, canvasRect.left);
    const overlapHeight = Math.min(blockRect.bottom, canvasRect.bottom) - Math.max(blockRect.top, canvasRect.top);
    return overlapWidth > 2 && overlapHeight > 2;
  }

  function getCanvasInstanceElements() {
    const canvas = getCanvas();
    if (!canvas) return null;
    return Array.from(canvas.querySelectorAll('.instance'))
      .filter(el => isVisibleCanvasInstance(el, canvas));
  }

  function getCanvasInstanceCount() {
    const instances = getCanvasInstanceElements();
    if (instances === null) return -1;
    return instances.length;
  }

  function getCanvasInstanceNames() {
    const instances = getCanvasInstanceElements();
    if (!instances) return [];
    return instances
      .map(el => (el.dataset?.itemText || el.getAttribute?.('data-item-text') || el.textContent || '')
        .replace(/\s+/g, ' ').trim())
      .filter(Boolean);
  }

  function checkSidebarRefresh(items) {
    const topNow = items.slice(0, 12).map(itemName).filter(Boolean);
    if (!priorTop) {
      priorTop = topNow;
      return false;
    }
    if (topNow.length < 6 || priorTop.length < 6) {
      priorTop = topNow;
      return false;
    }
    const oldSet = new Set(priorTop);
    const overlap = topNow.filter(name => oldSet.has(name)).length / Math.max(topNow.length, priorTop.length);
    priorTop = topNow;
    return overlap < 0.45;
  }

  function saveCraftResponse(token, data) {
    if (!token || token !== activeToken || !data || typeof data !== 'object') return;
    // Store even a Nothing result: it is a real, completed game response and should
    // trigger clearing immediately rather than waiting for the five-second fallback.
    if (typeof data.result === 'string') captured.set(token, data);
  }

  function installNetworkTap() {
    // The game may use fetch or XMLHttpRequest depending on its current frontend bundle.
    // Tap both so a Nothing response is handled as soon as the game receives it.
    if (!wrappedFetch || window.fetch !== wrappedFetch) {
      originalFetch = window.fetch;
      wrappedFetch = function (...args) {
        const input = args[0];
        const url = typeof input === 'string' ? input : (input && input.url) || '';
        const token = activeToken;
        const promise = Reflect.apply(originalFetch, this, args);
        if (token && String(url).includes(API_FRAGMENT)) {
          promise.then(response => {
            response.clone().json().then(data => saveCraftResponse(token, data)).catch(() => {});
          }).catch(() => {});
        }
        return promise;
      };
      window.fetch = wrappedFetch;
    }

    const xhrProto = window.XMLHttpRequest && window.XMLHttpRequest.prototype;
    if (xhrProto && (!wrappedXhrOpen || xhrProto.open !== wrappedXhrOpen || xhrProto.send !== wrappedXhrSend)) {
      originalXhrOpen = xhrProto.open;
      originalXhrSend = xhrProto.send;

      wrappedXhrOpen = function (method, url, ...rest) {
        try { this.__icraUrl = String(url || ''); } catch (_) {}
        return Reflect.apply(originalXhrOpen, this, [method, url, ...rest]);
      };

      wrappedXhrSend = function (...args) {
        const xhr = this;
        const url = String(xhr.__icraUrl || '');
        const token = activeToken;
        if (token && url.includes(API_FRAGMENT)) {
          xhr.addEventListener('load', () => {
            if (token !== activeToken) return;
            try {
              const data = xhr.responseType === 'json'
                ? xhr.response
                : JSON.parse(xhr.responseText || 'null');
              saveCraftResponse(token, data);
            } catch (_) {}
          }, { once: true });
        }
        return Reflect.apply(originalXhrSend, xhr, args);
      };

      xhrProto.open = wrappedXhrOpen;
      xhrProto.send = wrappedXhrSend;
    }
  }

  function restoreNetworkTap() {
    if (wrappedFetch && window.fetch === wrappedFetch && originalFetch) {
      window.fetch = originalFetch;
    }
    const xhrProto = window.XMLHttpRequest && window.XMLHttpRequest.prototype;
    if (xhrProto) {
      if (wrappedXhrOpen && xhrProto.open === wrappedXhrOpen && originalXhrOpen) {
        xhrProto.open = originalXhrOpen;
      }
      if (wrappedXhrSend && xhrProto.send === wrappedXhrSend && originalXhrSend) {
        xhrProto.send = originalXhrSend;
      }
    }
    activeToken = 0;
    wrappedFetch = null;
    originalFetch = null;
    wrappedXhrOpen = null;
    wrappedXhrSend = null;
    originalXhrOpen = null;
    originalXhrSend = null;
  }

  function visibleYesButton() {
    return Array.from(document.querySelectorAll('button'))
      .find(button => button.textContent.trim().toLowerCase() === 'yes' && button.getClientRects().length > 0);
  }

  async function waitUntil(predicate, timeoutMs, pollMs = 25) {
    const started = Date.now();
    while (Date.now() - started < timeoutMs) {
      if (stopRequested) return false;
      try {
        if (predicate()) return true;
      } catch (_) {}
      await sleep(pollMs);
    }
    return false;
  }

  async function waitForCanvasEmptyStable(timeoutMs) {
    const started = Date.now();
    let emptySince = null;
    let lastStatusAt = 0;

    // Poll actual visible blocks. A missing canvas (-1) is never treated as empty.
    while (!stopRequested && Date.now() - started < timeoutMs) {
      const count = getCanvasInstanceCount();
      const names = getCanvasInstanceNames();

      if (count === 0) {
        if (emptySince === null) emptySince = Date.now();
        if (Date.now() - emptySince >= CLEAR_EMPTY_STABLE_MS) return true;
      } else {
        emptySince = null;
        const now = Date.now();
        if (now - lastStatusAt >= 500) {
          const detail = count < 0
            ? 'Canvas element not currently found'
            : `${count} visible block(s) remain${names.length ? `: ${names.join(', ')}` : ''}`;
          setStatus(`${detail}. Checking again every ${CLEAR_POLL_MS} ms; no new drag will start.`);
          lastStatusAt = now;
        }
      }
      await sleep(CLEAR_POLL_MS);
    }
    return false;
  }

  async function clearCanvasUntilEmpty(reason = 'Clearing canvas') {
    let clearAttempts = 0;
    let lastUnavailableStatus = 0;

    // Keep issuing a fresh Clear action until the board is verified empty.
    // This deliberately has no timeout or retry ceiling. Stop is the only escape.
    while (!stopRequested) {
      const countBefore = getCanvasInstanceCount();

      // A missing canvas is not empty. Only a real canvas with zero visible blocks
      // can pass the stability check.
      if (countBefore === 0) {
        setStatus(`${reason}: canvas looks empty; doing a quick confirmation check…`);
        const verified = await waitForCanvasEmptyStable(CLEAR_EMPTY_STABLE_MS + 300);
        if (verified) {
          setStatus(`${reason}: canvas verified empty after ${clearAttempts} Clear attempt(s). Safe to continue.`);
          return true;
        }
        if (stopRequested) return false;
        // A block reappeared (or the canvas could not be verified); issue Clear again.
      }

      const clearButton = document.querySelector(CLEAR_SELECTOR);
      if (!clearButton || !clearButton.isConnected || clearButton.getClientRects().length === 0) {
        const now = Date.now();
        if (now - lastUnavailableStatus > 1000) {
          setStatus(`${reason}: Clear button is not currently available. Retrying until the canvas is empty…`);
          lastUnavailableStatus = now;
        }
        await sleep(CLEAR_RETRY_PAUSE_MS);
        continue;
      }

      clearAttempts++;
      setStatus(`${reason}: clicking Clear again (attempt ${clearAttempts}); checking for confirmation…`);
      try {
        clearButton.click();
      } catch (error) {
        setStatus(`${reason}: Clear click failed (attempt ${clearAttempts}). Retrying…`);
        await sleep(CLEAR_RETRY_PAUSE_MS);
        continue;
      }

      // Some game builds show a Yes button; others clear immediately.
      // Look for confirmation frequently, then click it as soon as it appears.
      const confirmStarted = Date.now();
      let confirmationHandled = false;
      while (!stopRequested && Date.now() - confirmStarted < CLEAR_CONFIRM_TIMEOUT_MS) {
        const yesButton = visibleYesButton();
        if (yesButton) {
          try {
            yesButton.click();
            confirmationHandled = true;
            setStatus(`${reason}: clicked Yes for Clear attempt ${clearAttempts}; checking the board…`);
          } catch (error) {
            setStatus(`${reason}: could not click Yes (attempt ${clearAttempts}); retrying Clear…`);
          }
          break;
        }
        if (getCanvasInstanceCount() === 0) break;
        await sleep(50);
      }
      if (stopRequested) return false;

      // After each clear action, check frequently. If blocks remain, the outer
      // loop clicks Clear again instead of waiting out a long fixed timeout.
      const checkStarted = Date.now();
      while (!stopRequested && Date.now() - checkStarted < CLEAR_ACTION_CHECK_MS) {
        const count = getCanvasInstanceCount();
        if (count === 0) {
          const verified = await waitForCanvasEmptyStable(CLEAR_EMPTY_STABLE_MS + 500);
          if (verified) {
            setStatus(`${reason}: canvas verified empty after ${clearAttempts} Clear attempt(s). Safe to continue.`);
            return true;
          }
          break;
        }
        await sleep(CLEAR_POLL_MS);
      }
      if (stopRequested) return false;

      const remaining = getCanvasInstanceCount();
      if (remaining === 0) {
        // Empty can be transient; loop once more to verify before proceeding.
        continue;
      }
      const names = getCanvasInstanceNames();
      setStatus(`${reason}: ${remaining < 0 ? 'canvas is not currently readable' : `${remaining} visible block(s) remain${names.length ? `: ${names.join(', ')}` : ''}`}. Repeating Clear now…`);
      await sleep(CLEAR_RETRY_PAUSE_MS);
    }
    return false;
  }

  async function waitForCanvasResult(resultName, timeoutMs = 1200) {
    return waitUntil(() => getCanvasInstanceNames().some(name =>
      name === resultName || name.includes(resultName)
    ), timeoutMs, 20);
  }

  async function dragItemToPoint(item, point) {
    if (!item || !item.isConnected) throw new Error('A sidebar item disappeared before it could be dragged.');
    item.scrollIntoView({ block: 'nearest', inline: 'nearest' });
    await sleep(35);

    const rect = item.getBoundingClientRect();
    if (!rect.width || !rect.height) throw new Error('A sidebar item is not visible; scroll the Random list and try again.');

    const start = {
      x: rect.left + rect.width / 2,
      y: rect.top + rect.height / 2
    };

    item.dispatchEvent(new MouseEvent('mousedown', {
      bubbles: true, cancelable: true, view: window,
      clientX: start.x, clientY: start.y, button: 0, buttons: 1
    }));
    await sleep(DRAG_START_MS);

    const steps = DRAG_STEPS;
    for (let i = 1; i <= steps; i++) {
      if (stopRequested) break;
      const t = i / steps;
      const eased = t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2;
      const x = start.x + (point.x - start.x) * eased;
      const y = start.y + (point.y - start.y) * eased;
      document.dispatchEvent(new MouseEvent('mousemove', {
        bubbles: true, cancelable: true, view: window,
        clientX: x, clientY: y, button: 0, buttons: 1
      }));
      await sleep(DRAG_STEP_MS);
    }

    document.dispatchEvent(new MouseEvent('mouseup', {
      bubbles: true, cancelable: true, view: window,
      clientX: point.x, clientY: point.y, button: 0, buttons: 0
    }));
    await sleep(DROP_SETTLE_MS);
  }

  function canvasCenter() {
    const canvas = getCanvas();
    if (!canvas) throw new Error('Could not find the Infinite Craft play area.');
    const rect = canvas.getBoundingClientRect();
    if (!rect.width || !rect.height) throw new Error('The play area is not visible.');
    return { x: rect.left + rect.width * 0.52, y: rect.top + rect.height * 0.50 };
  }

  async function waitForCraftResponse(token) {
    const started = Date.now();
    while (Date.now() - started < RESULT_TIMEOUT_MS) {
      if (stopRequested) return null;
      if (captured.has(token)) return captured.get(token);
      await sleep(RESULT_POLL_MS);
    }
    return null;
  }

  function makePairAtCursor(items) {
    if (carriedText) {
      while (cursor < items.length && itemName(items[cursor]) === carriedText) cursor++;
      if (cursor >= items.length) return null;
      const nextItem = items[cursor++];
      return { first: null, second: nextItem, carry: true };
    }

    while (cursor < items.length - 1) {
      const first = items[cursor++];
      const second = items[cursor++];
      if (itemName(first) && itemName(second) && itemName(first) !== itemName(second)) {
        return { first, second, carry: false };
      }
    }
    return null;
  }

  async function attemptNext(items) {
    lastAttemptHadReadableResponse = false;
    lastAttemptIssue = '';
    const pair = makePairAtCursor(items);
    updateStats();
    if (!pair) {
      lastAttemptIssue = 'There were not two usable items at the current Random-list position.';
      return false;
    }

    const names = pair.carry
      ? `${carriedText} + ${itemName(pair.second)}`
      : `${itemName(pair.first)} + ${itemName(pair.second)}`;
    attempts++;
    updateStats();
    setStatus(`Trying ${names}… Listening for the game response (fetch + XHR).`);

    try {
      const point = canvasCenter();
      if (!pair.carry) {
        await dragItemToPoint(pair.first, point);
        if (stopRequested) return true;
      }

      // Listen immediately before the second drop, when the game requests the recipe.
      const token = ++tokenCounter;
      captured.delete(token);
      activeToken = token;
      await dragItemToPoint(pair.second, point);
      if (stopRequested) return true;

      const data = await waitForCraftResponse(token);
      activeToken = 0;

      if (!data || typeof data.result !== 'string' || !data.result.trim()) {
        lastAttemptIssue = `No readable game response for ${names} within 5 seconds.`;
        setStatus(`ERROR: ${lastAttemptIssue} Clearing the canvas…`);
        await clearCanvasUntilEmpty('Recovery cleanup');
        carriedText = null;
        recoveryCount++;
        updateStats();
        return true;
      }

      const resultName = data.result.trim();
      lastAttemptHadReadableResponse = true;
      if (resultName.toLowerCase() === 'nothing') {
        nothingCount++;
        carriedText = null;
        updateStats();
        setStatus(`No combination: ${names}. Clearing the canvas and moving to the next pair…`);
        await clearCanvasUntilEmpty('Recovery cleanup');
        return true;
      }

      results++;
      // A personal new item is absent from the player's saved collection at the start
      // of this run (and from results already created during this run).
      const isNewForPlayer = itemBaselineReady && !knownItemNames.has(resultName);
      if (isNewForPlayer) newItemsCount++;
      knownItemNames.add(resultName);

      // The API's isNew flag is the game's worldwide First Discovery marker.
      const isFirstDiscovery = data.isNew === true;
      if (isFirstDiscovery) newDiscoveriesCount++;

      carriedText = resultName;
      updateStats();
      const labels = [
        ...(isNewForPlayer ? ['NEW ITEM'] : []),
        ...(isFirstDiscovery ? ['WORLD FIRST DISCOVERY'] : [])
      ];
      const marker = labels.length ? ` [${labels.join(' + ')}]` : '';
      const baselineWarning = itemBaselineReady ? '' : ' (New-item baseline unavailable; worldwide discoveries still count.)';
      setStatus(`${data.emoji || ''} ${resultName} created${marker}. Waiting for it to appear, then continuing…${baselineWarning}`);
      const resultVisible = await waitForCanvasResult(resultName, 1200);
      if (!resultVisible) {
        lastAttemptHadReadableResponse = false;
        lastAttemptIssue = `The game returned ${resultName}, but it did not appear on the canvas within 1.2 seconds.`;
        setStatus(`ERROR: ${lastAttemptIssue} Clearing the canvas…`);
        await clearCanvasUntilEmpty('Recovery cleanup');
        carriedText = null;
        recoveryCount++;
        updateStats();
        return true;
      }
      setStatus(`${data.emoji || ''} ${resultName} created${marker}. Continuing immediately…${baselineWarning}`);
      return true;
    } catch (error) {
      activeToken = 0;
      lastAttemptHadReadableResponse = false;
      lastAttemptIssue = error?.message || String(error);
      // Recover from an interrupted drag or transient game error by clearing only the canvas.
      // If the clear control/confirmation is unavailable, let the outer handler stop safely.
      if (stopRequested) return true;
      setStatus(`Temporary error: ${error?.message || error}. Clearing the canvas, then repeatedly clicking Clear and checking visible blocks every 100 ms until empty…`);
      await clearCanvasUntilEmpty('Recovery cleanup');
      carriedText = null;
      recoveryCount++;
      updateStats();
      return true;
    }
  }

  async function run(singleTest) {
    if (running) return;
    running = true;
    stopRequested = false;
    $('icra-test').disabled = true;
    $('icra-start').disabled = true;
    $('icra-stop').disabled = false;

    let testFinished = false;
    try {
      // This outer recovery loop is intentional. Start does not quit for missing
      // controls, temporary page errors, sort-menu issues, or transient game errors.
      // The only normal way out is the user's Stop button (or one-pair Test mode).
      while (!stopRequested && !testFinished) {
        try {
          installNetworkTap();
          const gameReady = await waitForGameControls();
          if (!gameReady || stopRequested) break;

          // Keep trying until Random has actually been selected and verified.
          const randomReady = await ensureRandomSort();
          if (!randomReady || stopRequested) break;

          let items = getSidebarItems();
          let lastItemsStatusAt = 0;
          while (!stopRequested && items.length < 2) {
            const now = Date.now();
            if (now - lastItemsStatusAt > 1200) {
              setStatus('Waiting for at least two items in the Random sidebar. I will keep checking…');
              lastItemsStatusAt = now;
            }
            await sleep(300);
            items = getSidebarItems();
          }
          if (stopRequested) break;

          if (knownItemNames.size === 0) seedKnownItemNames();
          if (itemBaselineSource === 'not loaded') {
            itemBaselineSource = knownItemNames.size ? 'sidebar fallback' : 'unavailable';
          }

          // On every Start/Test and every top-level recovery, clear the board,
          // keep pressing Clear as needed, and wait for a verified empty canvas.
          cursor = 0;
          carriedText = null;
          priorTop = items.slice(0, 12).map(itemName);
          updateStats();
          setStatus('Startup cleanup: repeatedly clearing the canvas until it is empty, then taking out two Random items…');
          const startupCleared = await clearCanvasUntilEmpty('Startup cleanup');
          if (!startupCleared || stopRequested) break;

          cursor = 0;
          carriedText = null;
          priorTop = getSidebarItems().slice(0, 12).map(itemName);
          updateStats();
          setStatus(singleTest
            ? 'Canvas is clean. Testing the first two items from the Random list…'
            : 'Canvas is clean. Starting with the first two items from the Random list…');

          if (singleTest) {
            // Test mode aims to complete one real pair. If a drag or response
            // fails, clean the board, return to the top of the Random list, and
            // retry the same first pair. It ends after a readable result or Stop.
            let testRetries = 0;
            while (!stopRequested && !lastAttemptHadReadableResponse) {
              const currentItems = getSidebarItems();
              if (currentItems.length < 2) {
                setStatus('Test: waiting for two items in the Random sidebar…');
                await sleep(250);
                continue;
              }

              cursor = 0;
              carriedText = null;
              updateStats();
              await attemptNext(currentItems);
              if (lastAttemptHadReadableResponse || stopRequested) break;

              testRetries++;
              const issue = lastAttemptIssue || 'The pair did not produce a readable result.';
              setStatus(`Test attempt ${testRetries} did not complete: ${issue} Clearing the canvas and retrying the first two Random items. Press Stop to cancel.`);
              await clearCanvasUntilEmpty('Test retry cleanup');
              if (stopRequested) break;
              cursor = 0;
              carriedText = null;
              await sleep(250);
            }
            testFinished = lastAttemptHadReadableResponse;
            break;
          }

          while (!stopRequested) {
            // If the user or game changes the sort mode, restore Random and
            // restart at the top rather than using a stale list position.
            const currentSortControl = getSortControl();
            if (!currentSortControl || !sortAlreadyRandom(currentSortControl)) {
              setStatus('Random sorting changed or is temporarily unavailable. Restoring Random before continuing…');
              const restored = await ensureRandomSort();
              if (!restored || stopRequested) break;
              cursor = 0;
              priorTop = null;
              carriedText = null;
              await clearCanvasUntilEmpty('Sort recovery cleanup');
              if (stopRequested) break;
              priorTop = getSidebarItems().slice(0, 12).map(itemName);
            }

            const latestItems = getSidebarItems();
            if (latestItems.length < 2) {
              setStatus('Waiting for two items in the Random sidebar…');
              await sleep(300);
              continue;
            }

            if (checkSidebarRefresh(latestItems)) {
              if (carriedText || getCanvasInstanceCount() > 0) {
                setStatus('The Random sidebar refreshed. Clearing the previous result and restarting at the top…');
                await clearCanvasUntilEmpty('Random refresh cleanup');
                if (stopRequested) break;
              }
              cursor = 0;
              carriedText = null;
              updateStats();
            }

            if (cursor >= latestItems.length - (carriedText ? 0 : 1)) {
              setStatus('Reached the end of this Random list. Waiting for it to refresh…');
              await sleep(200);
              continue;
            }

            const didAttempt = await attemptNext(latestItems);
            if (!didAttempt) {
              setStatus('Waiting for the Random list to refresh…');
              await sleep(200);
            }
          }
        } catch (error) {
          if (stopRequested) break;
          recoveryCount++;
          updateStats();
          console.error('[Infinite Craft Random Pair Automator] Temporary run error; retrying:', error);
          setStatus(`Temporary error: ${error?.message || String(error)}. I will keep trying to recover. Press Stop to end.`);
          activeToken = 0;

          // If a canvas exists, repeatedly clear it before retrying setup.
          // clearCanvasUntilEmpty itself retries without a limit.
          if (getCanvas()) {
            await clearCanvasUntilEmpty('Automatic error recovery');
          }
          if (stopRequested) break;
          cursor = 0;
          carriedText = null;
          priorTop = null;
          await sleep(350);
        }
      }

      if (singleTest && testFinished && !stopRequested) {
        if (carriedText) {
          setStatus(`Test finished successfully: ${carriedText} is on the canvas. Click Start to continue; continuous Start mode runs until you press Stop.`);
        } else {
          setStatus('Test finished: Infinite Craft returned Nothing. The board has been cleared. Click Start for continuous mode.');
        }
      } else if (singleTest && !testFinished && !stopRequested) {
        setStatus('Test did not finish. Press Start to run continuously or Stop to end.');
      }
    } finally {
      activeToken = 0;
      restoreNetworkTap();
      running = false;
      $('icra-test').disabled = false;
      $('icra-start').disabled = false;
      $('icra-stop').disabled = true;
      updateStats();
      if (stopRequested && $('icra-status').textContent === 'Stopping…') {
        setStatus('Stopped because you pressed Stop. Any successful result remains on the canvas.');
      }
    }
  }

  $('icra-test').addEventListener('click', () => { void run(true); });
  $('icra-start').addEventListener('click', () => { void run(false); });
  $('icra-stop').addEventListener('click', () => {
    stopRequested = true;
    setStatus('Stopping after the current safe action…');
  });
  $('icra-hide').addEventListener('click', () => {
    const body = panel.querySelector('.icra-body');
    body.hidden = !body.hidden;
  });

  const initialItems = getSidebarItems();
  const baselineCount = seedKnownItemNames();
  if (initialItems.length >= 2 && getCanvas()) {
    priorTop = initialItems.slice(0, 12).map(itemName);
    setStatus(`Ready. Found ${initialItems.length} sidebar items and ${baselineCount} items in your starting collection. Random sorting will be selected automatically when you press Start or Test.`);
  } else {
    setStatus('Panel loaded. Open Infinite Craft’s Random sidebar, then refresh the page.');
  }
})();
