const socket = io();

// State
let currentState = 'INIT';

// DOM Elements
const setupScreen = document.getElementById('setup-screen');
const proofWorkspace = document.getElementById('proof-workspace');
const setupForm = document.getElementById('setup-form');
const sequentDisplay = document.getElementById('sequent-display');
const statusMessage = document.getElementById('status-message');
const variablesList = document.getElementById('variables-list');
const rulesList = document.getElementById('rules-list');
const logContent = document.getElementById('log-content');

// Helpers
function fillPreset(ctx, type) {
    document.getElementById('context').value = ctx;
    document.getElementById('type').value = type;
}

function toggleConsole() {
    document.getElementById('console-log').classList.toggle('closed');
}

function appendLog(msg) {
    logContent.textContent += msg; // + '\n';
    logContent.scrollTop = logContent.scrollHeight;
}

// Socket Events
socket.on('connect', () => {
    console.log('Connected to server');
});

socket.on('output', (data) => {
    appendLog(data);
    if (data.includes('*** PROOF COMPLETE ***')) {
        statusMessage.textContent = 'Proof Completed Successfully!';
        statusMessage.style.color = '#10b981'; // Success green
        alert('Proof Completed Successfully!');
    }
});

socket.on('sequent', (text) => {
    // Replace { ?NUM } with buttons
    // Regex for hole: \{ \?(\d+) \}
    const html = text.replace(/\{ \?(\d+) \}/g, (match, id) => {
        return `<button class="hole-btn" onclick="selectHole(${id})">?${id}</button>`;
    });
    sequentDisplay.innerHTML = html;
});

socket.on('state', (state) => {
    currentState = state;
    console.log('State changed to:', state);

    // Reset lists if needed
    if (state === 'IDLE') {
        statusMessage.textContent = 'Select a hole to continue.';
        statusMessage.style.color = '#eab308';
        variablesList.innerHTML = '';
        rulesList.innerHTML = '';
    } else if (state === 'SELECT_RULE') {
        statusMessage.textContent = 'Select a rule to apply.';
        statusMessage.style.color = '#3b82f6';
    } else if (state === 'SELECT_VAR') {
        statusMessage.textContent = 'Select a variable.';
        statusMessage.style.color = '#10b981';
    } else if (state === 'WAITING_FOR_TYPE') {
        statusMessage.textContent = 'Initializing type...';
    }
});

socket.on('variables', (vars) => {
    variablesList.innerHTML = '';
    vars.forEach(v => {
        const btn = document.createElement('button');
        btn.className = 'action-btn';
        btn.textContent = `${v.cleanName} : ${v.type}`;
        btn.onclick = () => {
            // Janet requires "x@1". The parsed 'v' has 'id' = "x@1".
            sendInput(v.id);
        };
        variablesList.appendChild(btn);
    });
});

socket.on('rules', (rules) => {
    rulesList.innerHTML = '';
    rules.forEach(r => {
        const btn = document.createElement('button');
        btn.className = 'action-btn';
        btn.textContent = r;
        btn.onclick = () => sendInput(r);
        rulesList.appendChild(btn);
    });
});

// User Actions
setupForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const context = document.getElementById('context').value;
    const type = document.getElementById('type').value;

    socket.emit('start', { context, type });

    setupScreen.classList.add('hidden');
    proofWorkspace.classList.remove('hidden');
});

function selectHole(id) {
    if (currentState === 'IDLE') {
        sendInput(id.toString());
    } else {
        alert('Not in hole selection mode.');
    }
}

function sendInput(text) {
    socket.emit('input', text);
}

function resetProof() {
    // Hide workspace, show setup
    proofWorkspace.classList.add('hidden');
    setupScreen.classList.remove('hidden');

    // Reset internal state
    currentState = 'INIT';
    statusMessage.textContent = 'Waiting for engine...';
    statusMessage.style.color = '#94a3b8';
    variablesList.innerHTML = '';
    rulesList.innerHTML = '';
    sequentDisplay.textContent = 'Initializing...';
    logContent.textContent = '';

    // Reset form
    document.getElementById('context').value = '';
    document.getElementById('type').value = '';

    // Disconnect/Reconnect to ensure fresh backend process
    socket.disconnect();
    socket.connect();
}

// On load
// Initialize if needed
