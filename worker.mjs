import { parentPort } from 'node:worker_threads';

const STACK_BASE = 0x28000000, STACK_SIZE = 2 * 1024 * 1024;
let ex = null;

parentPort.on('message', async (msg) => {
  try {
  if (msg.type === 'init') {
    const instance = await WebAssembly.instantiate(msg.module, { env: { memory: msg.memory } });
    ex = instance.exports;
    ex.__stack_pointer.value = STACK_BASE + (msg.workerId + 1) * STACK_SIZE;
    parentPort.postMessage({ type: 'ready', workerId: msg.workerId });
    return;
  }
  if (msg.type === 'bfsExpand') {
    ex.bfsExpand(msg.participants);
    parentPort.postMessage({ type: 'bfsExpandDone' });
    return;
  }
  if (msg.type === 'bfsMerge') {
    ex.bfsMerge(msg.participants);
    parentPort.postMessage({ type: 'bfsMergeDone' });
    return;
  }
  if (msg.type === 'run') {
    const used = ex.runJob(msg.job, msg.slice);
    parentPort.postMessage({ type: 'runDone', seq: msg.seq, job: msg.job, used, best: ex.jobBestLenOf(msg.job), done: ex.jobDoneOf(msg.job) });
    return;
  }
  if (msg.type === 'guaranteed') {
    ex.solveGuaranteed(msg.job);
    parentPort.postMessage({ type: 'guaranteedDone', job: msg.job, best: ex.jobBestLenOf(msg.job) });
    return;
  }
  } catch (err) {
    parentPort.postMessage({ type: 'fatal', message: String(err && err.message || err) });
  }
});
