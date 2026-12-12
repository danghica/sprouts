import {spawnSync} from 'node:child_process';
import {readFileSync,mkdirSync} from 'node:fs';
import {resolve} from 'node:path';
process.chdir(resolve(import.meta.dirname,'..'));
mkdirSync('build',{recursive:true});
const run=(cmd,args)=>{const r=spawnSync(cmd,args,{stdio:'inherit'});if(r.status!==0)process.exit(r.status||1);};
run('lake',['build']);
run('lake',['env','lean','Audit.lean']);
run('lake',['env','lean','--run','Test.lean']);
run('node',['--check','web/app.js']);
const generated='build/regenerated-engine.cj';
run('lake',['env','lean','--run','Emit.lean',generated,'serveSprouts']);
if(readFileSync(generated,'utf8')!==readFileSync('generated/engine.cj','utf8')){
 console.error('generated/engine.cj is stale. Run node scripts/build.mjs generate.');process.exit(1);
}
console.log('Proof audit, interpreter checks, browser syntax and checked-emission regeneration passed.');
