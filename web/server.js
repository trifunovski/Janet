const express = require('express');
const http = require('http');
const { Server } = require("socket.io");
const { spawn } = require('child_process');
const path = require('path');

const app = express();
const server = http.createServer(app);
const io = new Server(server);

app.use(express.static('public'));

let janetProcess = null;

io.on('connection', (socket) => {
    console.log('A user connected');

    socket.on('start', (data) => {
        if (janetProcess) {
            try {
                janetProcess.kill();
            } catch (e) {
                console.log("Error killing process:", e);
            }
        }

        const cwd = path.resolve(__dirname, '..');
        janetProcess = spawn('./llpa1.native', [], { cwd: cwd });

        // Store session data for handshake
        janetProcess.sessionData = data;

        janetProcess.stdout.on('data', (chunk) => {
            const output = chunk.toString();
            console.log('stdout:', output);
            socket.emit('output', output);
            parseOutput(output, socket);
        });

        janetProcess.stderr.on('data', (chunk) => {
            console.error('stderr:', chunk.toString());
            socket.emit('error', chunk.toString());
        });

        janetProcess.on('close', (code) => {
            console.log(`Janet process exited with code ${code}`);
            socket.emit('status', 'exited');
            janetProcess = null;
        });
    });

    socket.on('input', (input) => {
        if (janetProcess) {
            console.log('Sending input:', input);
            janetProcess.stdin.write(input + '\n');
        }
    });

    socket.on('disconnect', () => {
        if (janetProcess) {
            janetProcess.kill();
            janetProcess = null;
        }
    });
});

function parseOutput(output, socket) {
    if (!janetProcess) return;

    // Auto-respond to prompts
    // Use sessionData to respond to initial prompts
    if (output.includes('Enter the context:') && janetProcess.sessionData && !janetProcess.sessionData.contextSent) {
        console.log('Detected context prompt, sending:', janetProcess.sessionData.context);
        janetProcess.stdin.write(janetProcess.sessionData.context + '\n');
        janetProcess.sessionData.contextSent = true;
    }
    else if (output.includes('Enter the intended type of the term:') && janetProcess.sessionData && !janetProcess.sessionData.typeSent) {
        console.log('Detected type prompt, sending:', janetProcess.sessionData.type);
        janetProcess.stdin.write(janetProcess.sessionData.type + '\n');
        janetProcess.sessionData.typeSent = true;
    }

    if (output.includes('Enter the intended type of the term:')) {
        socket.emit('state', 'WAITING_FOR_TYPE');
    } else if (output.includes('Enter the desired hole #:')) {
        socket.emit('state', 'IDLE'); // Ready for hole selection
    } else if (output.includes('Select a rule to be applied:')) {
        socket.emit('state', 'SELECT_RULE');
    } else if (output.includes('Select the variable to which to apply the rule:')) {
        socket.emit('state', 'SELECT_VAR');
    } else if (output.includes('Select the meta-variable to which to apply the rule:')) {
        socket.emit('state', 'SELECT_MV');
    }

    // Capture parsing logic for variables
    // pattern: "You can use the following variables: x@1 : A, y@2 : B"
    const varMatch = output.match(/You can use the following variables: (.*)/);
    if (varMatch) {
        const varStr = varMatch[1];
        // expected format: "x@1 : A, y@2 : B"
        // Split by comma
        const vars = varStr.split(',').map(v => {
            const parts = v.trim().split(' : ');
            if (parts.length >= 2) {
                const id = parts[0]; // e.g. x@1
                const type = parts[1];
                // Extract clean name "x" from "x@1"
                const cleanName = id.split('@')[0];
                return { id, cleanName, type };
            }
            return null;
        }).filter(v => v);
        socket.emit('variables', vars);
    }

    // Capture rules (though strict list from source code is known, dynamic parsing is cooler)
    const rulesMatch = output.match(/You can use the following rules: (.*)/);
    if (rulesMatch) {
        // "MV, Id, Xright"
        const rules = rulesMatch[1].split(',').map(r => r.trim());
        socket.emit('rules', rules);
    }

    // Capture current term/sequent
    // Logic: The sequent is printed before "Enter the desired hole #:"
    // pattern: "ctx  |- term : type"
    // This might be hard to regex perfectly because of multiline terms, 
    // but usually it prints the sequent on one line or block.
    // Looking at source: seqToString returns string, then print_endline.
    // We can try to capture lines containing " ⊢ " (using the unicode turnstile from source)
    const lines = output.split('\n');
    lines.forEach(line => {
        if (line.includes('⊢')) {
            socket.emit('sequent', line.trim());
        }
    });

    // Check for success
    if (output.includes('We are done!')) {
        console.log("Proof completed!");
        // You might want to emit a success state here
        socket.emit('output', "\n*** PROOF COMPLETE ***\n");
        socket.emit('state', 'COMPLETE'); // Add state transition
    }
}

const PORT = 3000;
server.listen(PORT, () => {
    console.log(`Server running on port ${PORT}`);
});
