import {spawn} from 'node:child_process';
import {mkdirSync} from 'node:fs';
import {resolve,join} from 'node:path';
import {homedir} from 'node:os';
import assert from 'node:assert/strict';

process.chdir(resolve(import.meta.dirname,'..'));
const base='http://127.0.0.1:8091';
const data=resolve('build',`http-test-${process.pid}`);
mkdirSync(data,{recursive:true});
const env={...process.env,PORT:'8091',PUBLIC_ORIGIN:base,SPROUTS_DATA:data,SPROUTS_ASSETS:resolve('web')};
if(process.platform==='darwin')env.DYLD_LIBRARY_PATH=join(process.env.CANGJIE_HOME||join(homedir(),'cangjiebuild/software/cangjie'),'runtime/lib/darwin_aarch64_cjnative');
let server;
const pause=ms=>new Promise(r=>setTimeout(r,ms));
async function start(){server=spawn(resolve('build/sprouts'),[],{env,stdio:['ignore','ignore','pipe']});let errors='';server.stderr.on('data',x=>errors+=x);for(let i=0;i<100;i++){if(server.exitCode!==null)throw Error(errors);try{if((await fetch(base+'/health')).ok)return;}catch{}await pause(100);}throw Error('Test server did not become ready.');}
async function stop(){const child=server;if(!child||child.exitCode!==null)return;const done=new Promise(r=>child.once('exit',r));child.kill('SIGTERM');await done;}
const requestId=()=>crypto.randomUUID().replaceAll('-','');
class Client{
 cookie='';
 async request(path,body,extra={}){const response=await fetch(base+path,{method:body===undefined?'GET':'POST',headers:{...(body===undefined?{}:{Origin:base,'Content-Type':'text/plain'}),...(this.cookie?{Cookie:this.cookie}:{}),...extra},body});const cookie=response.headers.get('set-cookie');if(cookie)this.cookie=cookie.split(';')[0];const text=await response.text();let value;try{value=JSON.parse(text);}catch{value=text;}return{status:response.status,value};}
 async init(){assert.equal((await this.request('/')).status,200);return this;}
}
try{
 await start();
 const a=await new Client().init(),b=await new Client().init(),c=await new Client().init();
 for(const value of ['0','7','-2','hello'])assert.equal((await a.request('/api/games/'+requestId(),value)).status,400);
 assert.equal((await a.request('/api/games/'+requestId(),'3',{Origin:'https://invalid.example'})).status,403);
 let moves=0,lastGame,lastState;
 for(let n=1;n<=6;n++){
  const createId=requestId(),created=await a.request('/api/games/'+createId,String(n));assert.equal(created.status,200);
  const again=await a.request('/api/games/'+createId,String(n));assert.deepEqual(again.value,created.value);
  const game=created.value.url.slice(3),path='/api/g/'+game;lastGame=game;
  let snapshot=(await a.request(path)).value;assert.equal(snapshot.state[1],0);assert.equal(snapshot.state[6],0);
  assert.equal((await b.request(path)).value.state[6],-1);assert.equal((await a.request(path)).value.state[1],0,'visiting must not join');
  const joins=await Promise.all([b.request(path+'/action/'+requestId(),'1,0'),c.request(path+'/action/'+requestId(),'1,0')]);
  assert.deepEqual(joins.map(x=>x.status).sort(),[200,409]);
  const opponent=joins[0].status===200?b:c,spectator=opponent===b?c:b;
  snapshot=(await a.request(path)).value;assert.equal(snapshot.state[1],1);
  assert.equal((await opponent.request(path)).value.state[6],1);assert.equal((await spectator.request(path)).value.state[6],-1);
  while(snapshot.state[1]===1){
   const seat=snapshot.state[0],actor=seat===0?a:opponent,revision=snapshot.state[2];
   const choices=await actor.request(path+'/moves');assert.equal(choices.status,200);assert.ok(choices.value.options.length>0);
   const choice=choices.value.options.slice(0,7),body=[2,revision,...choice].join(',');
   assert.equal((await spectator.request(path+'/action/'+requestId(),body)).status,403);
   assert.equal((await actor.request(path+'/action/'+requestId(),[2,revision-1,...choice].join(','))).status,409);
   const preview=await actor.request(path+'/preview',[revision,...choice].join(','));assert.equal(preview.status,200);
   assert.equal((await actor.request(path)).value.state[2],revision,'preview must not mutate');
   const stream=actor.request(path+'/stream',undefined,{'Last-Event-ID':String(revision)});
   const actionId=requestId(),accepted=await actor.request(path+'/action/'+actionId,body);assert.equal(accepted.status,200);
   assert.equal(accepted.value.state[2],revision+1);
   const event=await stream;assert.equal(event.status,200);assert.match(event.value,new RegExp(`id: ${revision+1}\\n`));
   const retry=await actor.request(path+'/action/'+actionId,body);assert.equal(retry.status,200);assert.deepEqual(retry.value,accepted.value);
   assert.equal((await actor.request(path+'/action/'+actionId,'3,'+(revision+1))).status,409);
   snapshot=accepted.value;moves++;
  }
  assert.equal(snapshot.state[3],1-snapshot.state[0]);assert.ok(snapshot.state[5]-n<3*n);assert.equal((await a.request(path+'/moves')).value.options.length,0);
  lastState=(await a.request(path)).value;
 }
 const extraCreated=await a.request('/api/games/'+requestId(),'2');
 const extraPath='/api/g/'+extraCreated.value.url.slice(3);
 assert.equal((await b.request(extraPath+'/action/'+requestId(),'1,0')).status,200);
 const invalidChoices=(await a.request(extraPath+'/moves')).value.options.slice(0,7);
 invalidChoices[5]=999;
 assert.equal((await a.request(extraPath+'/action/'+requestId(),[2,1,...invalidChoices].join(','))).status,400);
 assert.equal((await c.request(extraPath+'/action/'+requestId(),'3,1')).status,403);
 const resigned=await b.request(extraPath+'/action/'+requestId(),'3,1');
 assert.equal(resigned.status,200);assert.equal(resigned.value.state[1],2);assert.equal(resigned.value.state[3],0,'either player can resign off turn');
 await stop();await start();
 const restored=await a.request('/api/g/'+lastGame);assert.equal(restored.status,200);assert.deepEqual(restored.value,lastState,'restart restores both seat and complete state');
 const spectatorState=await new Client().init().then(client=>client.request('/api/g/'+lastGame));assert.equal(spectatorState.value.state[6],-1);
 console.log(`HTTP checks passed: 6 complete two-player games, ${moves} moves, concurrent joins, previews, SSE, idempotency, spectator rejection and restart recovery.`);
}finally{await stop();}
