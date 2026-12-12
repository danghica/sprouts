import {spawnSync} from 'node:child_process';
import {mkdirSync, readFileSync, writeFileSync, readdirSync, lstatSync, existsSync, symlinkSync} from 'node:fs';
import {resolve, dirname, join} from 'node:path';
import {homedir} from 'node:os';

const root = resolve(import.meta.dirname, '..');
process.chdir(root);
const mode = process.argv[2] || 'test';
const run = (cmd,args,env=process.env) => {
  const r = spawnSync(cmd,args,{env,stdio:'inherit'});
  if(r.status !== 0) process.exit(r.status || 1);
};
mkdirSync('build',{recursive:true}); mkdirSync('generated',{recursive:true});
run('lake',['build','Sprouts.Cjr.Records']);
const source=mode==='test'?'build/test-engine.cj':'generated/engine.cj';
run('lake',['env','lean','--run','Emit.lean',source,mode==='test'?'nativeTests':'serveSprouts']);
if(mode==='generate') process.exit(0);
const compiler=process.env.CJC || join(homedir(),'cangjiebuild/software/cangjie/bin/cjc');
const home=process.env.CANGJIE_HOME || resolve(dirname(compiler),'..');
const env={...process.env,CANGJIE_HOME:home};
if(process.platform==='darwin') {
  env.DYLD_LIBRARY_PATH=join(home,'runtime/lib/darwin_aarch64_cjnative');
  if(!env.SDKROOT) {
    const sdk=spawnSync('xcrun',['--show-sdk-path'],{encoding:'utf8'}).stdout.trim();
    const target=resolve('build/sdk');
    const copy=(dir)=>{for(const name of readdirSync(dir)) {
      const src=join(dir,name), stat=lstatSync(src);
      if(stat.isSymbolicLink()) continue;
      if(stat.isDirectory()) {copy(src);continue;}
      if(!name.endsWith('.tbd')) continue;
      const dst=join(target,src.slice(sdk.length));mkdirSync(dirname(dst),{recursive:true});
      writeFileSync(dst,readFileSync(src,'utf8').replace(/arm64e\.x1-[\w]+\s*,?\s*/g,'').replace(/,\s*\]/g,' ]').replaceAll('arm64e-','arm64-'));
    }};
    if(!existsSync(join(target,'usr/lib/libSystem.tbd'))) {
      copy(join(sdk,'usr/lib'));
      symlinkSync('libSystem.B.tbd',join(target,'usr/lib/libSystem.tbd'));
    }
    env.SDKROOT=target;
  }
}
const sources=mode==='test'?['native/Tests.cj']:['native/Host.cj'];
run(compiler,[source,...sources,...(mode==='test'?[]:['-lsqlite3']),'-o',`build/${mode==='test'?'tests':'sprouts'}`],env);
if(mode==='test') run(resolve('build/tests'),[],env);
if(mode==='serve') run(resolve('build/sprouts'),[],env);
