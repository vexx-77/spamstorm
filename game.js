(()=>{
'use strict';
const $=id=>document.getElementById(id);
const cv=$('c');let ctx=cv.getContext('2d');
let W=0,H=0,DPR=1;
let dynDPR=Math.min(matchMedia('(pointer:coarse)').matches?1.5:2,window.devicePixelRatio||1),ftEma=16,dynT=0,ftN=0;
function resize(){let rq=3;try{rq=S.set.res??3}catch(e){}DPR=Math.min(rq===3?dynDPR:[1,1.5,2][rq],window.devicePixelRatio||1);W=cv.clientWidth||innerWidth;H=cv.clientHeight||innerHeight;cv.width=Math.round(W*DPR);cv.height=Math.round(H*DPR)}
addEventListener('resize',resize);resize();
const rnd=(a,b)=>a+Math.random()*(b-a),TAU=Math.PI*2;
const fmt=t=>{t=Math.max(0,Math.floor(t));return Math.floor(t/60)+':'+String(t%60).padStart(2,'0')};
const big=n=>n>=1e6?(n/1e6).toFixed(1)+'M':n>=1e4?(n/1e3).toFixed(1)+'k':String(Math.round(n));
const dnum=n=>n<10?String(Math.round(n*10)/10):big(n);
const ARENA=2000,MAX_W=6,MAX_SK=3;

/* ---------- SAVE (localStorage + cookie) ---------- */
const SKEY='spamstorm_v3';
const DECOR=(()=>{let sd=1337;const rn=()=>(sd=(sd*16807)%2147483647)/2147483647;const a=[];for(let i=0;i<170;i++){const an=rn()*6.2832,r=Math.sqrt(rn())*(2000-60);a.push({x:Math.cos(an)*r,y:Math.sin(an)*r,k:Math.floor(rn()*4),s:12+rn()*26,rot:rn()*6.28,h:rn()})}return a})();
const DEFSET={music:.5,sfx:.8,bs:1,shake:true,nums:true,mapLeft:false,layout:{},gfx:2,res:3,cap:0};
let S={stars:0,perm:{},ach:{},best:{stage:0,kills:0,time:0},runs:0,total:0,ts:0,set:{}};
function readCookie(){try{const m=document.cookie.split('; ').find(c=>c.startsWith(SKEY+'='));return m?JSON.parse(decodeURIComponent(m.slice(SKEY.length+1))):null}catch(e){return null}}
function readLS(){try{return JSON.parse(localStorage.getItem(SKEY))}catch(e){return null}}
(()=>{const a=readLS(),b=readCookie();const pick=[a,b].filter(x=>x&&typeof x==='object').sort((x,y)=>(y.ts||0)-(x.ts||0))[0];if(pick)S=Object.assign(S,pick);S.best=Object.assign({stage:0,kills:0,time:0},S.best||{});S.set=Object.assign({},DEFSET,S.set||{});S.set.layout=S.set.layout||{};if(!S.set.optv){S.set.res=3;S.set.optv=1}})();
resize();
function persist(){S.ts=Date.now();const j=JSON.stringify(S);try{localStorage.setItem(SKEY,j)}catch(e){}
  try{document.cookie=SKEY+'='+encodeURIComponent(j)+';max-age=31536000;path=/;SameSite=Lax'}catch(e){}}
const perm=id=>S.perm[id]||0;

/* ---------- AUDIO ---------- */
let AC=null,sfxBus=null,musBus=null,musLP=null,NB=null;
function audioInit(){if(AC){if(AC.state==='suspended')AC.resume();return}try{const AX=window.AudioContext||window.webkitAudioContext;try{AC=new AX({latencyHint:'balanced'})}catch(e){AC=new AX()}
  AC.onstatechange=()=>{if(AC.state!=='running'&&!document.hidden)setTimeout(()=>{try{AC.resume()}catch(e){}},50)};
  const comp=AC.createDynamicsCompressor();comp.threshold.value=-20;comp.ratio.value=5;comp.knee.value=8;const mk=AC.createGain();mk.gain.value=2;const lim=AC.createDynamicsCompressor();lim.threshold.value=-1.5;lim.knee.value=0;lim.ratio.value=20;lim.attack.value=.002;lim.release.value=.12;comp.connect(mk);mk.connect(lim);lim.connect(AC.destination);
  sfxBus=AC.createGain();sfxBus.connect(comp);musLP=AC.createBiquadFilter();musLP.type='lowpass';musLP.frequency.value=12000;musBus=AC.createGain();musLP.connect(musBus);musBus.connect(comp);
  NB=AC.createBuffer(1,AC.sampleRate,AC.sampleRate);const d=NB.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;
  applyVol();startMusic()}catch(e){AC=null}}
function applyVol(){if(!AC)return;sfxBus.gain.value=S.set.sfx*.75;musBus.gain.value=S.set.music*.55}
const sndT={};
function gate(key,gap){if(!key)return true;const n=AC.currentTime;if(sndT[key]&&n-sndT[key]<gap)return false;sndT[key]=n;return true}
let VC=0;const VMAX=22;
function tone(f,dur,o={}){if(!AC||!S.set.sfx||AC.state!=='running'||VC>=VMAX||!gate(o.key,o.gap||0))return;const t=AC.currentTime+(o.delay||0);
  if(!isFinite(f))return;const osc=AC.createOscillator(),g=AC.createGain();osc.type=o.type||'triangle';osc.frequency.setValueAtTime(f,t);if(o.slide)osc.frequency.exponentialRampToValueAtTime(Math.max(30,f+o.slide),t+dur);
  g.gain.setValueAtTime(0,t);g.gain.linearRampToValueAtTime(o.vol||.2,t+(o.att||.004));g.gain.exponentialRampToValueAtTime(.0008,t+dur);
  let n=osc;if(o.lp){const f2=AC.createBiquadFilter();f2.type='lowpass';f2.frequency.value=o.lp;osc.connect(f2);n=f2}
  n.connect(g);g.connect(sfxBus);VC++;osc.onended=()=>{VC--;try{g.disconnect()}catch(e){}};osc.start(t);osc.stop(t+dur+.03)}
function beep(f,dur,type,vol,slide,key,gap){tone(f,dur,{type,vol:(vol||.2)*.6,slide,key,gap,lp:3000})}
function nz(dur,o={}){if(!AC||!S.set.sfx||AC.state!=='running'||VC>=VMAX||!gate(o.key,o.gap||0))return;const t=AC.currentTime+(o.delay||0);
  const src=AC.createBufferSource(),g=AC.createGain(),f=AC.createBiquadFilter();src.buffer=NB;f.type=o.hp?'highpass':'lowpass';f.frequency.value=o.hp||o.lp||8000;
  g.gain.setValueAtTime(o.vol||.2,t);g.gain.exponentialRampToValueAtTime(.0008,t+dur);src.connect(f);f.connect(g);g.connect(sfxBus);VC++;src.onended=()=>{VC--;try{g.disconnect()}catch(e){}};src.start(t,Math.random()*.5);src.stop(t+dur+.02)}
const PENT=[0,3,5,7,10];
const SFX={
  shoot:()=>tone(1500,.05,{type:'square',vol:.035,slide:-900,lp:3500,key:'sh',gap:.045}),
  hit:()=>nz(.03,{vol:.05,hp:2500,key:'hit',gap:.035}),
  kill:()=>tone(260,.09,{type:'sine',vol:.09,slide:420,key:'kill',gap:.035}),
  gem:p=>{const n=Math.floor(p)%15;tone(660*Math.pow(2,(PENT[n%5]+12*Math.floor(n/5))/12),.08,{type:'sine',vol:.07,key:'gem',gap:.03})},
  coin:()=>{tone(1318,.07,{type:'sine',vol:.1,key:'coin',gap:.05});tone(1976,.12,{type:'sine',vol:.08,delay:.06})},
  hurt:()=>{tone(190,.22,{type:'sawtooth',vol:.16,slide:-110,lp:900,key:'hurt',gap:.12});nz(.1,{vol:.12,lp:1500,key:'hn',gap:.12})},
  lvl:()=>[0,4,7,12,16].forEach((s,i)=>tone(523*Math.pow(2,s/12),.18,{type:'triangle',vol:.1,lp:4000,delay:i*.06})),
  boom:()=>{nz(.35,{vol:.22,lp:700,key:'boom',gap:.06});tone(80,.3,{type:'sine',vol:.25,slide:-45,key:'boomb',gap:.06})},
  zap:()=>{nz(.09,{vol:.07,hp:3500,key:'zap',gap:.08});tone(2200,.08,{type:'sawtooth',vol:.03,slide:-1600,lp:6000})},
  wave:()=>tone(140,.32,{type:'sine',vol:.16,slide:260,key:'wave',gap:.2}),
  boss:()=>{tone(73,.9,{type:'sawtooth',vol:.2,lp:400,slide:-20});tone(110,.9,{type:'sawtooth',vol:.12,lp:600,delay:.35,slide:-30});nz(.6,{vol:.1,lp:300})},
  ach:()=>[0,7,12,19].forEach((s,i)=>tone(784*Math.pow(2,s/12),.3,{type:'sine',vol:.08,delay:i*.07})),
  ult:()=>{tone(55,1.3,{type:'sine',vol:.35,slide:-25});nz(1.1,{vol:.3,lp:900});tone(220,.6,{type:'sawtooth',vol:.06,lp:1200,slide:-180})},
  heal:()=>[0,4,7].forEach((s,i)=>tone(660*Math.pow(2,s/12),.2,{type:'sine',vol:.1,delay:i*.07})),
  skill:()=>tone(380,.18,{type:'triangle',vol:.14,slide:520,lp:3000}),
  shield:()=>tone(1100,.18,{type:'sine',vol:.13,slide:-500,key:'shd',gap:.1}),
  ui:()=>tone(880,.05,{type:'triangle',vol:.07,slide:220,lp:4000,key:'ui',gap:.04}),
  nav:()=>tone(1320,.025,{type:'sine',vol:.035,key:'nav',gap:.03}),
  slow:()=>{tone(600,1,{type:'sawtooth',vol:.08,slide:-480,lp:900});nz(.8,{vol:.1,lp:500})},
};
/* procedural music: A minor synthwave loop; intensity rises with bosses; muffled in slow-mo and menus-in-game */
const MUS={step:0,next:0,timer:null};

const mtf=m=>440*Math.pow(2,(m-69)/12);
function startMusic(){if(MUS.timer||!AC)return;MUS.next=AC.currentTime+.1;MUS.timer=setInterval(schedMusic,40)}
function mnote(f,t,dur,type,vol,lp){const o=AC.createOscillator(),g=AC.createGain(),fl=AC.createBiquadFilter();o.type=type;o.frequency.value=f;fl.type='lowpass';fl.frequency.value=lp;
  g.gain.setValueAtTime(0,t);g.gain.linearRampToValueAtTime(vol,t+.01);g.gain.exponentialRampToValueAtTime(.0008,t+dur);o.connect(fl);fl.connect(g);g.connect(musLP);o.start(t);o.stop(t+dur+.05)}
function mkick(t){const o=AC.createOscillator(),g=AC.createGain();o.frequency.setValueAtTime(140,t);o.frequency.exponentialRampToValueAtTime(45,t+.12);g.gain.setValueAtTime(.5,t);g.gain.exponentialRampToValueAtTime(.001,t+.2);o.connect(g);g.connect(musLP);o.start(t);o.stop(t+.22)}
function mhat(t,v,len){const s=AC.createBufferSource(),f=AC.createBiquadFilter(),g=AC.createGain();s.buffer=NB;f.type='highpass';f.frequency.value=7000;g.gain.setValueAtTime(v,t);g.gain.exponentialRampToValueAtTime(.001,t+(len||.04));s.connect(f);f.connect(g);g.connect(musLP);s.start(t,Math.random()*.5);s.stop(t+.15)}
const _=null,TR={
 menu:{bpm:92,A:[[57,60,64],[53,57,60],[48,52,55],[55,59,62]],B:[[50,53,57],[52,55,59],[53,57,60],[52,56,59]],bass:[0,_,_,_,_,_,_,_,7,_,_,_,_,_,_,_],arp:[0,1,2,3,2,1,0,1],aw:'sine',av:.035,kick:[],hat:[2,6,10,14],sn:[],lp:1500},
 L1:{bpm:112,A:[[57,60,64],[53,57,60],[48,52,55],[55,59,62]],B:[[53,57,60],[55,59,62],[57,60,64],[52,55,59]],bass:[0,_,0,_,0,_,12,_,0,_,0,_,0,_,12,_],arp:[0,1,2,1,0,2,1,2],aw:'square',av:.03,kick:[0,4,8,12],hat:[2,6,10,14],sn:[],lp:1900},
 L2:{bpm:120,A:[[50,53,57],[55,59,62],[50,53,57],[48,52,55]],B:[[53,57,60],[52,55,59],[50,53,57],[45,49,52]],bass:[0,_,_,0,_,_,12,_,_,0,_,_,10,_,7,_],arp:[0,2,1,3,0,2,3,1],aw:'square',av:.028,kick:[0,6,8,14],hat:[2,4,6,10,12,14],sn:[4,12],lp:2200},
 L3:{bpm:100,A:[[52,55,59],[53,57,60],[52,55,59],[50,53,57]],B:[[48,52,55],[47,50,54],[45,48,52],[47,51,54]],bass:[0,_,_,_,_,_,_,1,0,_,_,_,_,_,_,_],arp:[0,_,2,_,1,_,3,2],aw:'triangle',av:.045,kick:[0,10],hat:[4,12],sn:[8],lp:1600},
 L4:{bpm:138,A:[[48,51,55],[48,51,55],[44,48,51],[46,50,53]],B:[[41,44,48],[43,46,50],[44,48,51],[43,47,50]],bass:[0,0,12,0,0,12,0,0,0,0,12,0,10,0,7,0],arp:[0,1,2,3,0,1,2,3],aw:'sawtooth',av:.022,kick:[0,4,8,12],hat:[1,2,3,5,6,7,9,10,11,13,14,15],sn:[4,12],lp:2600},
 L5:{bpm:126,A:[[47,50,54],[43,47,50],[45,48,52],[42,46,49]],B:[[40,43,47],[42,45,49],[43,47,50],[42,46,49]],bass:[0,_,_,0,_,_,0,_,_,_,0,_,1,_,_,_],arp:[3,2,0,1,3,2,1,0],aw:'square',av:.026,kick:[0,3,8,11],hat:[2,6,10,14],sn:[4,12],lp:1700},
 boss:{bpm:150,A:[[45,48,52],[46,49,53],[45,48,52],[44,47,51]],B:[[41,45,48],[43,46,50],[44,47,51],[40,44,47]],bass:[0,0,0,12,0,0,1,0,0,0,0,12,0,1,0,13],arp:[0,1,2,3,2,1,3,0],aw:'sawtooth',av:.025,kick:[0,2,4,6,8,10,12,14],hat:[1,3,5,7,9,11,13,15],sn:[4,12],lp:3000}};
MUS.tr='menu';MUS.loop=0;
function wantTrack(){const inGame=state==='play'||state==='levelup'||state==='pause';if(!inGame||!G)return'menu';if(G.main)return'boss';return'L'+(G.stage||1)}
function msnare(t){const s=AC.createBufferSource(),f=AC.createBiquadFilter(),g=AC.createGain();s.buffer=NB;f.type='bandpass';f.frequency.value=1800;f.Q.value=.7;g.gain.setValueAtTime(.16,t);g.gain.exponentialRampToValueAtTime(.001,t+.14);s.connect(f);f.connect(g);g.connect(musLP);s.start(t,Math.random()*.5);s.stop(t+.16)}
function schedMusic(){if(!AC||AC.state!=='running')return;
  const muff=state==='pause'||state==='levelup'||(G&&G.od>0);musLP.frequency.setTargetAtTime(muff?700:12000,AC.currentTime,.15);
  const spb=()=>60/TR[MUS.tr].bpm/4;if(MUS.next<AC.currentTime-.05){while(MUS.next<AC.currentTime+.05){MUS.next+=spb();MUS.step=(MUS.step+1)%64}}
  while(MUS.next<AC.currentTime+.6){const w=wantTrack();if(w!==MUS.tr&&(MUS.step%16===0)){MUS.tr=w;MUS.step=0;MUS.loop=0}
    if(S.set.music>0&&!document.hidden)playStep(MUS.step,MUS.next,spb());MUS.next+=spb();MUS.step=(MUS.step+1)%64;if(MUS.step===0)MUS.loop++}}
function playStep(s,t,spb){
  const T=TR[MUS.tr],bar=Math.floor(s/16),st=s%16,ch=(MUS.loop%2?T.B:T.A)[bar],inGame=MUS.tr!=='menu';
  const intense=inGame&&G&&G.minis&&G.minis.length;
  if(T.kick.includes(st))mkick(t);if(T.hat.includes(st))mhat(t,.045);if(intense&&st%2===1)mhat(t,.02);if(T.sn.includes(st))msnare(t);
  const bo=T.bass[st];if(bo!=null)mnote(mtf(ch[0]-24+bo),t,spb*1.7,'sawtooth',inGame?.11:.07,inGame?650:420);
  const ai=T.arp[st%8];if(ai!=null){const n=ai>2?ch[ai-3]+12:ch[ai];mnote(mtf(n+12+(intense&&st>=8?12:0)),t,spb*.9,T.aw,T.av,T.lp)}
  if(st===0)for(const n of ch)mnote(mtf(n),t,spb*16,'sawtooth',.02,900);
  if(MUS.loop%4===3&&st%4===0&&bar===3)mnote(mtf(ch[2]+24),t,spb*2,'triangle',.03,2500);
}
/* ---------- DEFINITIONS ---------- */
const PERM=[
 {id:'hp',name:'Бронированный VPS',desc:'+8% к макс. HP',max:10,cost:40,g:1.45,ic:'HP'},
 {id:'dmg',name:'Оверклок',desc:'+5% урона',max:10,cost:50,g:1.45,ic:'⚡'},
 {id:'armor',name:'Укреплённый сервер',desc:'−3% входящего урона',max:5,cost:70,g:1.6,ic:'▣'},
 {id:'regen',name:'Автоперезапуск',desc:'+0.1% макс. HP в секунду',max:5,cost:60,g:1.6,ic:'+'},
 {id:'spd',name:'Быстрый пинг',desc:'+4% скорости',max:5,cost:35,g:1.5,ic:'»'},
 {id:'mag',name:'Магнитный парсер',desc:'+15% радиус сбора',max:5,cost:30,g:1.5,ic:'◉'},
 {id:'xp',name:'Кэш опыта',desc:'+5% опыта',max:8,cost:50,g:1.45,ic:'XP'},
 {id:'luck',name:'Удача',desc:'+20% шанс выпадения звёзд',max:5,cost:45,g:1.55,ic:'★'},
 {id:'ultc',name:'Конденсатор ульты',desc:'Ульта заряжается на 10% быстрее',max:5,cost:60,g:1.55,ic:'☢'},
 {id:'shield',name:'Стартовый щит',desc:'+1 заряд щита в начале забега',max:2,cost:150,g:2.2,ic:'⬡'},
 {id:'reroll',name:'Перебор',desc:'+1 перебор карточек за забег',max:3,cost:120,g:2,ic:'↻'},
 {id:'drone',name:'Стартовый дрон-парсер',desc:'Начинаешь забег с дроном-сборщиком',max:1,cost:500,g:1,ic:'⌂'},
 {id:'revive',name:'Бэкап',desc:'+1 воскрешение за забег',max:2,cost:400,g:2.5,ic:'♥'},
];
const permCost=p=>Math.round(p.cost*Math.pow(p.g,perm(p.id)));

const WD={
 ban:{name:'/ban',ic:'/b',col:'#4fd1ff',desc:'Баны с упреждением. Крепким врагам летит несколько, слабым — один',evo:'БАНХАММЕР',evoDesc:'Баны взрываются и пробивают всё',lv:['+1 снаряд, +урон','+урон, быстрее','+1 снаряд, пробивает 2 цели','+урон, быстрее']},
 orbit:{name:'Орбита модулей',ic:'◎',col:'#b48cff',desc:'Модули крутятся вплотную вокруг тебя',evo:'Кольцо модерации',evoDesc:'Второе кольцо в обратную сторону',lv:['+1 модуль, +урон, быстрее','+1 модуль, +урон','+урон','+2 модуля, +урон']},
 wave:{name:'Флуд-волна',ic:'≋',col:'#7dffb2',desc:'Волна бьёт по площади и отталкивает',evo:'DDoS-волна',evoDesc:'Оглушает и стягивает опыт',lv:['+радиус, +урон','чаще, +радиус, +урон','сильный толчок, +радиус, +урон','двойная волна, +радиус, +урон']},
 zap:{name:'.exec молния',ic:'ϟ',col:'#ffe066',desc:'Молния прыгает по приоритетным целям',evo:'Шторм eval()',evoDesc:'Три цепи разом',lv:['+1 прыжок','+урон','+1 прыжок, чаще','+2 прыжка, +урон']},
 mine:{name:'Стикер-мины',ic:'✱',col:'#ff7aa8',desc:'Мины разбрасываются вокруг и взрываются волной',evo:'Кассетный стикерпак',evoDesc:'Каждый взрыв раскидывает ещё 4 мины',lv:['+урон','+радиус взрыва','чаще','+1 мина за раз']},
 aura:{name:'Антиспам-фильтр',ic:'◌',col:'#5ef0e0',desc:'Аура: каждый враг внутри получает урон тиками',evo:'Карантин',evoDesc:'Двойной урон и замедление на 40%',lv:['+урон','+радиус','чаще тики','+урон, +радиус']},
 boomer:{name:'Бумеранг /kick',ic:'↺',col:'#ffd27a',desc:'Летит к цели и возвращается, режет всех на пути туда и обратно',evo:'Возврат 404',evoDesc:'+2 бумеранга, крупнее и больнее',lv:['+урон','+1 бумеранг','дальше, быстрее','+1 бумеранг, +урон']},
 laser:{name:'Луч /mute',ic:'━',col:'#ff6b8b',desc:'Быстрые лучи режут всё на линии, глушат: −40% скорости, стрелки и лекари молчат',evo:'Стробоскоп',evoDesc:'+2 луча, урон ×1.6, короткий стан',lv:['+урон, длиннее','+1 луч, быстрее','+урон, длиннее','+1 луч, быстрее']},
 missile:{name:'Капча-ракеты',ic:'⇡',col:'#ff9f43',desc:'Самонаводящиеся ракеты со взрывом по площади',evo:'Рекапча',evoDesc:'Каждый взрыв даёт ещё 3 мини-взрыва',lv:['+1 ракета','+радиус взрыва','+1 ракета, +урон','чаще, +урон']},
 trail:{name:'Лог-шлейф',ic:'≈',col:'#ff8a3d',desc:'Пока двигаешься, оставляешь горящий след',evo:'Сгоревшие логи',evoDesc:'След шире и замедляет врагов',lv:['+урон','дольше горит','шире','+урон, дольше']},
 shotgun:{name:'Дробь /spam',ic:'⁘',col:'#ffd27a',desc:'Залп дроби веером в ближайшего',evo:'Ковровая рассылка',evoDesc:'Вдвое больше дроби, пробивает двоих',lv:['+1 дробина, +урон','+2 дробины, +урон','+1 дробина, +урон','+1 дробина, +урон']},
 rail:{name:'Рельса /block',ic:'═',col:'#a8e6ff',desc:'Мощный выстрел насквозь через всю линию',evo:'Гиперрельса',evoDesc:'Урон ×1.6, взрывы на каждом попадании',lv:['+1 рельса, +урон','чаще, +урон','+урон','+1 рельса, +урон']},
 spikes:{name:'Шипы /report',ic:'✶',col:'#ff6b6b',desc:'Когда враг бьёт тебя телом, 30% урона блокируется и отлетает в него',evo:'Массовый репорт',evoDesc:'Блок 80%, отражённый урон ×2',lv:['блок 40%','блок 50%','блок 60%','блок 70%']},
 ping:{name:'Пинг /strike',ic:'⌖',col:'#c7a6ff',desc:'Метит самого живучего врага рядом, через полсекунды удар с неба по площади',evo:'Ковровый пинг',evoDesc:'Шире, оглушает, +2 цели',lv:['+урон','+1 цель, чаще','+урон, шире','+1 цель, +урон']},
 turret:{name:'Турель .cron',ic:'⊕',col:'#9be15d',desc:'Ставит турели, они стреляют сами по таймеру',evo:'Кластер cron',evoDesc:'Турели стреляют вдвое чаще и живут дольше',lv:['+урон','+1 турель','чаще ставит','+1 турель, +урон']},
};
const PD={
 might:{name:'Оптимизация',ic:'↑',desc:'Урон всех оружий ×1.10',max:5},
 haste:{name:'Асинхронность',ic:'⟳',desc:'Перезарядка всего (оружие, дроны, навыки) ×0.92',max:5},
 area:{name:'Широкий охват',ic:'⤢',desc:'Площадь всех атак ×1.08',max:5},
 boots:{name:'Низкий пинг',ic:'»',desc:'Скорость ×1.07',max:5},
 heart:{name:'Резерв памяти',ic:'♥',desc:'Макс. HP ×1.12 и лечит',max:5},
 regen:{name:'Самовосстановление',ic:'+',desc:'+0.25% макс. HP в секунду',max:5},
 shield:{name:'Щит',ic:'⬡',desc:'+1 заряд щита: удар проходит без урона, заряды восстанавливаются',max:4},
 magnet:{name:'Парсер',ic:'◉',desc:'Радиус сбора ×1.25',max:4},
 crit:{name:'Эксплойт',ic:'✕',desc:'+5% шанс крита (урон ×2.2)',max:5},
 armor:{name:'Файрвол',ic:'▣',desc:'Входящий урон ×0.93',max:5},
 multi:{name:'Многопоточность',ic:'∥',desc:'+1 снаряд: баны, рельсы, ракеты, бумеранги, мины; +2 дробины',max:2},
 growth:{name:'Машинное обучение',ic:'XP',desc:'Опыт ×1.08',max:4},
};
const SK={
 parse:{name:'Глобальный парсер',ic:'◉',cd:55,desc:'Собирает весь опыт и звёзды с арены',lv:'−15% перезарядки'},
 hotfix:{name:'Хотфикс',ic:'✚',cd:40,desc:'Мгновенно лечит 25% HP, излишек в оверхил',lv:'+10% лечения, −15% перезарядки'},
 kick:{name:'Кик-волна',ic:'⇶',cd:16,desc:'Отбрасывает всех вокруг и оглушает: медленнее ходят, слабее и реже бьют',lv:'дольше оглушение, шире'},
 freeze:{name:'Заморозка',ic:'❄',cd:22,desc:'Замораживает врагов рядом, замороженные получают +25% урона',lv:'дольше, шире'},
 dash:{name:'Рывок',ic:'➤',cd:6,desc:'Рывок в сторону движения с неуязвимостью, бьёт по пути',lv:'дальше, больнее, чаще'},
};
const ULT={
 purge:{name:'/purge',ic:'☢',need:260,desc:'Удар с орбиты: стирает мелочь в большом радиусе, сносит 60% мини-боссам (с полного HP не добивает)'},
 overdrive:{name:'Овердрайв',ic:'⚡',need:420,desc:'8 с: время для всех, кроме тебя, замедляется вдвое; входящий урон −50%, перезарядки вдвое быстрее, скорость +25%, вампиризм 1%'},
 blackhole:{name:'/dev/null',ic:'●',need:230,desc:'Чёрная дыра затягивает врагов, перемалывает и схлопывается'},
};
const MEGA={
 drone:{name:'Боевой дрон',ic:'⟁',max:4,desc:'Летает рядом и стреляет банами послабее, наводка умная'},
 collector:{name:'Дрон-парсер',ic:'⌂',max:3,desc:'Ищет, где больше опыта поближе, и собирает его парсером, опыт сразу засчитывается тебе'},
 ultamp:{name:'Усилитель ульты',ic:'☢',max:3,desc:'Ульта заряжается на 30% быстрее и сильнее бьёт',needUlt:1},
 backup:{name:'Резервный бэкап',ic:'♥',max:1,desc:'+1 воскрешение в этом забеге'},
};

const ET={
 spam:{hp:1,spd:64,r:11,dmg:8,xp:1,col:'#7ea6ff',g:'@'},
 scam:{hp:1,spd:120,r:9,dmg:6,xp:1,col:'#ffcf5a',g:'$',flank:1},
 chan:{hp:6,spd:40,r:21,dmg:15,xp:6,col:'#ff7aa8',g:'#'},
 shoot:{hp:2,spd:52,r:12,dmg:8,xp:3,col:'#7dffb2',g:'!',ranged:1},
 ref:{hp:2.5,spd:72,r:14,dmg:9,xp:2,col:'#b48cff',g:'%',split:1},
 refm:{hp:1,spd:112,r:8,dmg:6,xp:1,col:'#d4bcff',g:'%'},
 kami:{hp:1.6,spd:135,r:11,dmg:30,xp:2,col:'#ff8a3d',g:'*',kami:1},
 healer:{hp:3.5,spd:50,r:13,dmg:6,xp:4,col:'#5ef0e0',g:'+',healer:1},
 crate:{hp:3,spd:0,r:15,dmg:0,xp:5,col:'#3b4d86',g:'▣',crate:1},
 gold:{hp:6,spd:125,r:12,dmg:0,xp:10,col:'#ffd700',g:'★',flee:1},
 farm:{hp:.6,spd:105,r:8,dmg:5,xp:1,col:'#9be15d',g:'·',pack:5},
 click:{hp:2,spd:70,r:12,dmg:12,xp:2,col:'#ffe066',g:'»',dash:1},
 proxy:{hp:2.5,spd:60,r:13,dmg:9,xp:3,col:'#4fd1ff',g:'⇄',blink:1},
 farmer:{hp:9,spd:38,r:22,dmg:16,xp:7,col:'#6fbf5a',g:'▲',armor:.5},
 miner:{hp:3,spd:55,r:13,dmg:10,xp:3,col:'#ff9f43',g:'◎',bomb:1},
 phish:{hp:1.2,spd:115,r:10,dmg:7,xp:1,col:'#5ef0e0',g:'¶',flank:1},
 hook:{hp:2.5,spd:50,r:13,dmg:12,xp:4,col:'#a8e6ff',g:'?',ranged:1,rmin:300,rmid:380,rr:650,bs:430,cd:[3,4],br:4},
 clone:{hp:3,spd:68,r:15,dmg:9,xp:2,col:'#7ea6ff',g:'&',split:1,child:'clonem',nchild:3},
 clonem:{hp:1,spd:95,r:9,dmg:6,xp:1,col:'#9db8ff',g:'&'},
 bait:{hp:1.4,spd:150,r:10,dmg:26,xp:2,col:'#ffd27a',g:'◇',kami:1},
 lure:{hp:4,spd:45,r:14,dmg:6,xp:4,col:'#3fd1c0',g:'+',healer:1},
 packet:{hp:.5,spd:175,r:7,dmg:5,xp:1,col:'#ff6b6b',g:'>',pack:6},
 flood:{hp:3,spd:48,r:14,dmg:9,xp:4,col:'#ff9f43',g:'≡',ranged:1,spread:3,bs:200},
 zombie:{hp:3.5,spd:58,r:14,dmg:10,xp:3,col:'#c4466e',g:'Z',split:1,child:'packet',nchild:3},
 server:{hp:14,spd:32,r:26,dmg:20,xp:10,col:'#ff4d6d',g:'■',armor:.4},
 surge:{hp:2,spd:80,r:12,dmg:14,xp:2,col:'#ffcf5a',g:'↯',dash:1},
 troll:{hp:4,spd:62,r:14,dmg:12,xp:4,col:'#b48cff',g:'Ψ',blink:1,armor:.3},
 virus:{hp:2,spd:120,r:11,dmg:22,xp:2,col:'#ff7aa8',g:'☣',kami:1,split:1,child:'virm',nchild:2},
 virm:{hp:.8,spd:150,r:8,dmg:12,xp:1,col:'#ff9ec0',g:'☣',kami:1},
 admin:{hp:5,spd:42,r:15,dmg:10,xp:6,col:'#e0b0ff',g:'#',ranged:1,spread:5,bs:190},
 crypt:{hp:7,spd:45,r:19,dmg:14,xp:6,col:'#8a5cff',g:'⌘',armor:.45,split:1,child:'virm',nchild:3},
 shade:{hp:1.5,spd:135,r:10,dmg:9,xp:2,col:'#6b4fd1',g:'◐',dash:1},
 mini:{hp:70,spd:50,r:36,dmg:24,xp:50,col:'#b48cff',g:'☠',boss:1},
 main:{hp:520,spd:52,r:54,dmg:34,xp:200,col:'#ff4d6d',g:'☠',boss:1},
};
const LV={
 1:{name:'Спам-рассылка',sub:'Классика: спамеры, скамеры, каналы',fod:'spam',fast:'scam',summ:['kami','ref'],boss:'СПАМ-ЛЕВИАФАН',bcol:'#ff4d6d',atk:['ring','dash','summon','spiral'],
   pool:['ban','orbit','wave','aura','boomer','mine','trail','zap','spikes','ping'],start:'ban',fl:['rgba(40,60,140,.22)','rgba(30,40,100,.12)','rgba(90,30,90,.16)'],
   ros:[['spam',0,10],['scam',25,6],['chan',95,2.5],['shoot',170,1.2],['ref',180,3],['kami',230,2],['healer',270,.7]],minis:['НЕЙРО-СПАМЕР','КРИПТО-ПИРАМИДА','СЕТКА КАНАЛОВ']},
 2:{name:'Ботоферма',sub:'Стаи ботов, тараны, телепорты, минёры',fod:'farm',fast:'click',summ:['farm','farm'],boss:'ФЕРМА-МАТКА',bcol:'#7dde4f',atk:['ring','summon','mines','dash'],
   pool:['ban','shotgun','turret','mine','missile','orbit','trail','laser','spikes','ping'],start:'shotgun',fl:['rgba(40,110,60,.22)','rgba(30,80,40,.12)','rgba(110,90,20,.16)'],
   ros:[['farm',0,10],['click',30,4],['proxy',80,3],['miner',130,2.5],['farmer',170,2]],minis:['ГЛАВНЫЙ ФЕРМЕР','КЛИК-КОМБАЙН','ПРОКСИ-УЛЕЙ']},
 3:{name:'Фишинг',sub:'Снайперы, клоны, приманки-камикадзе',fod:'phish',fast:'phish',summ:['clonem','bait'],boss:'ВЕЛИКИЙ ФИШЕР',bcol:'#3fd1c0',atk:['snipe','hook','ring','summon'],
   pool:['rail','ban','zap','laser','boomer','missile','aura','orbit','spikes','ping'],start:'rail',fl:['rgba(30,110,130,.22)','rgba(20,70,100,.12)','rgba(30,40,120,.16)'],
   ros:[['phish',0,10],['clone',40,4],['bait',90,3],['hook',140,2],['lure',200,1]],minis:['КРЮЧОК','МАСТЕР КЛОНОВ','ЛОЖНЫЙ АДМИН']},
 4:{name:'DDoS',sub:'Пакетный шторм, дробовики, сервера-танки',fod:'packet',fast:'packet',summ:['packet','surge'],boss:'БОТНЕТ-ЯДРО',bcol:'#ff8a3d',atk:['spiral','summon','fan','dash'],
   pool:['shotgun','rail','wave','aura','trail','zap','missile','boomer','spikes','ping'],start:'shotgun',fl:['rgba(130,50,30,.22)','rgba(100,40,20,.12)','rgba(120,20,40,.16)'],
   ros:[['packet',0,10],['surge',30,4],['zombie',80,3],['flood',140,2],['server',190,1.5]],minis:['ФЛУДЕР','ПАКЕТНЫЙ ШТОРМ','ПЕРЕГРУЗ']},
 5:{name:'Даркнет',sub:'Тролли, вирусы, админы. Всё сразу',fod:'shade',fast:'shade',summ:['virm','troll'],boss:'ROOT',bcol:'#b48cff',atk:['ring','dash','summon','spiral','mines','snipe','hook','fan'],
   pool:null,start:'ban',fl:['rgba(70,30,120,.24)','rgba(40,20,80,.14)','rgba(110,20,90,.18)'],
   ros:[['shade',0,10],['troll',30,4],['virus',70,3],['admin',130,2],['crypt',180,1.5]],minis:['ТЁМНЫЙ ТРОЛЛЬ','КРИПТОР','ТЕНЕВОЙ АДМИН']}};
const LVN=5,lvd=()=>LV[G.stage]||LV[1];
const MINI_NAMES=['НЕЙРО-СПАМЕР','КРИПТО-ПИРАМИДА','БОТОФЕРМА','ДАРКНЕТ-РАССЫЛКА','ГЕНЕРАТОР ФЕЙКОВ','СЕТКА КАНАЛОВ'];
const MAIN_NAMES=['СПАМ-ЛЕВИАФАН','ГИДРА РАССЫЛОК','ЯДРО БОТНЕТА','ВЛАДЫКА РЕФОК','ПОСЛЕДНИЙ СКАМ'];
const SUMMON_T=150;

const ACH=[
 {id:'k500',name:'Модератор',desc:'Убить 500 ботов за забег',r:15},
 {id:'k3000',name:'Чистильщик чатов',desc:'Убить 3000 ботов за забег',r:40},
 {id:'k10000',name:'Банхаммер на поток',desc:'Убить 10000 ботов за забег',r:100},
 {id:'mini1',name:'Первый мини-босс',desc:'Победить мини-босса',r:15},
 {id:'mini5',name:'Охотник',desc:'5 мини-боссов за забег',r:40},
 {id:'stage2',name:'Чат очищен',desc:'Пройти уровень 1',r:40},
 {id:'stage3',name:'Ботнет трещит',desc:'Пройти уровень 2',r:80},
 {id:'stage5',name:'Легенда модерации',desc:'Пройти уровень 4',r:200},
 {id:'mut3',name:'Эволюция зла',desc:'Пережить 3 мутации',r:40},
 {id:'evo',name:'Эволюция',desc:'Эволюционировать оружие',r:30},
 {id:'full',name:'Полный стек',desc:'Занять все 6 слотов оружия',r:30},
 {id:'swarm',name:'Рой',desc:'3 боевых дрона в одном забеге',r:40},
 {id:'ult50',name:'Ковровая очистка',desc:'Убить 50 врагов одной ультой',r:30},
 {id:'gold',name:'Золотая жила',desc:'Поймать золотого бота',r:20},
 {id:'nohit',name:'Неуязвимый',desc:'90 секунд без урона после 3:00',r:40},
 {id:'lvl40',name:'Сеньор',desc:'Достичь 40 лвл бота',r:50},
 {id:'combo300',name:'Флудилка',desc:'Комбо ×300',r:40},
];

/* ---------- INPUT ---------- */
const IS_TOUCH=matchMedia('(pointer:coarse)').matches||('ontouchstart' in window&&!matchMedia('(pointer:fine)').matches),HAS_KB=matchMedia('(pointer:fine)').matches||!IS_TOUCH;
const keys={};let keyUsed=false;
const ACTS=[['up','Вверх'],['down','Вниз'],['left','Влево'],['right','Вправо'],['sk1','Навык 1'],['sk2','Навык 2'],['sk3','Навык 3'],['ult','Ульта'],['boss','Призвать босса'],['pause','Пауза']];
const KB_DEF={up:'KeyW',down:'KeyS',left:'KeyA',right:'KeyD',sk1:'KeyQ',sk2:'KeyE',sk3:'KeyR',ult:'Space',boss:'KeyB',pause:'KeyP'};
const PB_DEF={move:0,sk1:2,sk2:3,sk3:1,ult:0,boss:4,pause:9};const MOVES=['Левый стик (L3)','Правый стик (R3)','Крестовина'];
const KB2_DEF={up:'ArrowUp',down:'ArrowDown',left:'ArrowLeft',right:'ArrowRight',sk1:null,sk2:null,sk3:null,ult:null,boss:null,pause:null},PB2_DEF={move:2,sk1:null,sk2:null,sk3:null,ult:null,boss:null,pause:null};
let KB={...KB_DEF},PB={...PB_DEF},KB2={...KB2_DEF},PB2={...PB2_DEF};
try{if(S.set.kb)KB={...KB_DEF,...S.set.kb};if(S.set.pad){PB={...PB_DEF,...S.set.pad};for(const k of['up','down','left','right'])delete PB[k];if(typeof PB.move!=='number'||PB.move>2)PB.move=0}if(S.set.kb2)KB2={...KB2_DEF,...S.set.kb2};if(S.set.pad2)PB2={...PB2_DEF,...S.set.pad2}}catch(e){}
const kIs=(c,a)=>c&&(KB[a]===c||KB2[a]===c),pIs=(i,a)=>PB[a]===i||PB2[a]===i,kDown=a=>keys[KB[a]]||(KB2[a]&&keys[KB2[a]]);
function setBind(kind,a,slot,v){const M=kind==='kb'?[KB,KB2]:[PB,PB2],old=M[slot][a];if(v!=null)for(const o of [0,1])for(const b in M[o])if(b!=='move'&&M[o][b]===v&&!(b===a&&o===slot))M[o][b]=slot===o?old:(o===0?old:null);M[slot][a]=v;
  if(kind==='kb'){S.set.kb={...KB};S.set.kb2={...KB2}}else{S.set.pad={...PB};S.set.pad2={...PB2}}persist();updHints()}
function keyName(c){if(!c)return'—';if(c.startsWith('Key'))return c.slice(3);if(c.startsWith('Digit'))return c.slice(5);return({Space:'Пробел',ShiftLeft:'LShift',ShiftRight:'RShift',ControlLeft:'LCtrl',ControlRight:'RCtrl',AltLeft:'LAlt',AltRight:'RAlt',ArrowUp:'↑',ArrowDown:'↓',ArrowLeft:'←',ArrowRight:'→',Enter:'Enter',Tab:'Tab',Escape:'Esc',Backspace:'⌫'})[c]||c.replace('Numpad','Num')}
let rebind=null;
addEventListener('keydown',e=>{
  if(rebind&&rebind.kind==='kb'){e.preventDefault();if(e.code!=='Escape')setBind('kb',rebind.a,rebind.slot,e.code);rebind=null;renderBinds();return}
  keys[e.code]=true;const realKey=e.code&&e.key!=='Unidentified'&&!/^(Gamepad|Button)/i.test(e.code)&&!/^Gamepad/i.test(e.key);if(realKey){if(!keyUsed){keyUsed=true;updHints()}if(pad.last){pad.last=0;updHints()}}
  if(state==='play'){
    const c=e.code;if(kIs(c,'pause')||c==='Escape')openPause();
    else if(kIs(c,'ult')){e.preventDefault();fireUlt()}
    else if(kIs(c,'boss'))summonBoss();
    else if(kIs(c,'sk1'))useSkill(0);else if(kIs(c,'sk2'))useSkill(1);else if(kIs(c,'sk3'))useSkill(2);
  }
  else if(state==='pause'&&!$('pause').hidden&&(kIs(e.code,'pause')||e.code==='Escape'))resume();
  else if(e.code==='Escape'&&!rebind){const vis=screens.find(id=>!$(id).hidden);const bk={shop:'bShopBack',achs:'bAchBack',help:'bHelpBack',settings:'bSetBack',binds:'bBindBack'}[vis];if(bk)$(bk).click()}
  else if(state==='levelup'){const n=+e.key;if(n>=1&&n<=3){const c=$('luCards').querySelectorAll('button.card')[n-1];if(c)c.click()}}
});
addEventListener('keyup',e=>{keys[e.code]=false});
const joy={on:false,id:null,ox:0,oy:0,x:0,y:0};
const pad={idx:-1,type:'xbox',ax:0,ay:0,u:0,d:0,l:0,r:0,prev:[],last:0,navT:0};
const PADN={xbox:['A','B','X','Y','LB','RB','LT','RT','View','Menu','LS','RS','D↑','D↓','D←','D→','Xbox'],ps:['✕','○','□','△','L1','R1','L2','R2','Share','Options','L3','R3','D↑','D↓','D←','D→','PS']};
function padType(id){id=id.toLowerCase();if(/xbox|xinput|045e/.test(id))return'xbox';if(/054c|playstation|dualshock|dualsense|wireless controller|ps[345]/.test(id))return'ps';return'xbox'}
function padName(i){return i==null?'—':(PADN[pad.type][i]||('B'+i))}
const padOn=()=>pad.idx>=0&&pad.last>0;
let padSeen=false;function padFound(g){const nw=pad.idx!==g.index||!padSeen;pad.idx=g.index;pad.type=padType(g.id);pad.last=performance.now();if(nw){padSeen=true;S.set.hadPad=1;toastMsg('ГЕЙМПАД',(pad.type==='ps'?'PlayStation':'Xbox')+' подключён');if(G)buildSkillBar();renderBinds();renderSettings&&!$('settings').hidden&&renderSettings();autoFocus();updHints()}}
addEventListener('gamepadconnected',e=>padFound(e.gamepad));
addEventListener('gamepaddisconnected',e=>{if(e.gamepad.index===pad.idx){pad.idx=-1;padSeen=false;pad.ax=pad.ay=0;pad.u=pad.d=pad.l=pad.r=0;toastMsg('ГЕЙМПАД','Отключён');if(G)buildSkillBar()}});
function padRumble(ms,str,cb){let info='геймпад не найден';try{const gp=[...navigator.getGamepads()].find(g=>g&&g.index===pad.idx);if(gp){const va=gp.vibrationActuator;
  if(va&&va.playEffect){const ef=va.effects||[va.type].filter(Boolean);const kind=!ef.length||ef.includes('dual-rumble')?'dual-rumble':ef[0];info='vibrationActuator ('+kind+(ef.length?'; есть: '+ef.join(','):'')+')';
    const pr=va.playEffect(kind,{startDelay:0,duration:ms,strongMagnitude:str,weakMagnitude:Math.min(1,str*1.1),leftTrigger:str*.6,rightTrigger:str*.6});if(pr&&pr.then&&cb)pr.then(r=>cb(info+' → '+r),e=>cb(info+' → ошибка: '+e.message));else if(cb)cb(info);return}
  const h=gp.hapticActuators&&gp.hapticActuators[0];if(h&&h.pulse){info='hapticActuators';h.pulse(str,ms);if(cb)cb(info);return}info='браузер не даёт вибрацию для этого геймпада'}}catch(e){info='ошибка: '+e.message}if(cb)cb(info)}
document.addEventListener('click',e=>{const b=e.target.closest&&e.target.closest('button');if(b&&!b.disabled&&!b.closest('#skills')&&!['ultBtn','sumBtn','pauseBtn'].includes(b.id)){audioInit();SFX.ui()}},true);
document.addEventListener('pointerdown',e=>{if(e.pointerType==='mouse'&&pad.last){pad.last=0;updHints()}},true);
let hovB=null;document.addEventListener('pointerover',e=>{if(e.pointerType!=='mouse')return;const b=e.target.closest&&e.target.closest('button');if(b&&b!==hovB&&!b.disabled&&state!=='play'){SFX.nav()}hovB=b},true);
function navFocus(dx,dy){const scr=screens.map(id=>$(id)).find(el=>!el.hidden);const root=scr||document;const els=[...root.querySelectorAll('button,input[type=range]')].filter(b=>b.offsetParent&&!b.disabled&&b.getBoundingClientRect().width>0);if(!els.length)return;
  let cur=document.activeElement;if(!els.includes(cur)){els[0].focus();return}const a=cur.getBoundingClientRect(),ax=a.left+a.width/2,ay=a.top+a.height/2;let best=null,bs=1e9;
  for(const b of els){if(b===cur)continue;const r=b.getBoundingClientRect();let along,side;
    if(dy){along=dy>0?r.top-a.bottom:a.top-r.bottom;side=Math.max(0,r.left-a.right,a.left-r.right)}else{along=dx>0?r.left-a.right:a.left-r.right;side=Math.max(0,r.top-a.bottom,a.top-r.bottom)}
    if(along<-6)continue;const sc=Math.max(0,along)+side*3;if(sc<bs){bs=sc;best=b}}
  if(best){best.focus();best.scrollIntoView({block:'nearest'});SFX.nav()}}
function autoFocus(){if(!padOn())return;setTimeout(()=>{const vis=screens.find(id=>!$(id).hidden);if(!vis)return;const pref={menu:'bPlay',pause:'bResume',over:'bAgain'}[vis];const el=pref?$(pref):[...$(vis).querySelectorAll('button,input[type=range]')].find(e=>e.offsetParent&&!e.disabled);if(el&&el.offsetParent)el.focus({preventScroll:true})},60)}
let padScanT=0;function pollPad(){if(!navigator.getGamepads)return;if(pad.idx<0){const t=performance.now();if(t<padScanT)return;padScanT=t+1000}let gps;try{gps=[...(navigator.getGamepads()||[])]}catch(e){return}let gp=pad.idx>=0?gps.find(g=>g&&g.index===pad.idx):null;
  if(!gp||!gp.connected){gp=null;for(const g of gps)if(g&&g.connected){gp=g;break}if(gp)padFound(gp);else if(pad.idx>=0){pad.idx=-1;padSeen=false;pad.last=0;pad.ax=pad.ay=0;pad.u=pad.d=pad.l=pad.r=0;toastMsg('ГЕЙМПАД','отключён');if(G)buildSkillBar();updHints()}}
  if(!gp)return;const B=gp.buttons.map(b=>b&&(b.pressed||b.value>.5)),pr=pad.prev;let any=false;
  if(rebind&&rebind.kind==='pad'&&rebind.a==='move'){const A=gp.axes;if(Math.hypot(A[0]||0,A[1]||0)>.7)setMove(rebind.slot,0);else if(Math.hypot(A[2]||0,A[3]||0)>.7)setMove(rebind.slot,1)}
  const ms=[PB.move||0,PB2.move];let bx=0,by=0,bm=0;const dp=ms.includes(2);for(const mv of ms){if(mv!==0&&mv!==1)continue;const ai=mv*2,ax=gp.axes[ai]||0,ay=gp.axes[ai+1]||0,m=ax*ax+ay*ay;if(m>.04&&m>bm){bm=m;bx=ax;by=ay}}pad.ax=bx;pad.ay=by;
  pad.u=dp&&B[12];pad.d=dp&&B[13];pad.l=dp&&B[14];pad.r=dp&&B[15];
  const lx=gp.axes[0]||0,ly=gp.axes[1]||0;pad.nx=Math.abs(lx)>.6?Math.sign(lx):0;pad.ny=Math.abs(ly)>.6?Math.sign(ly):0;
  for(let i=0;i<B.length;i++)if(B[i]&&!pr[i]){any=true;onPadBtn(i)}
  if(any||pad.ax||pad.ay){const was=padOn();pad.last=performance.now();if(!was){if(G)buildSkillBar();updHints();autoFocus()}}
  if(state!=='play'&&state!=='layout'){const t=performance.now();const nx=pad.nx||(B[15]?1:B[14]?-1:0),ny=pad.ny||(B[13]?1:B[12]?-1:0);
    const dk=nx+','+ny;if(nx||ny){if(t>pad.navT||dk!==pad.navD){pad.navD=dk;const ae=document.activeElement;
        if(ae&&ae.type==='range'&&nx&&!ny){ae.value=+ae.value+nx*(+ae.step||1);ae.dispatchEvent(new Event('input',{bubbles:true}));ae.dispatchEvent(new Event('change',{bubbles:true}))}else navFocus(nx,ny);
        pad.navT=t+(pad.held?140:320);pad.held=1}}else{pad.held=0;pad.navD=''}}
  pad.prev=B}
function setMove(slot,v){pad.navT=performance.now()+600;const M=[PB,PB2],o=1-slot,old=M[slot].move;if(M[o].move===v){if(o===0){if(old==null){rebind=null;renderBinds();return}PB.move=old}else PB2.move=old}M[slot].move=v;S.set.pad={...PB};S.set.pad2={...PB2};persist();rebind=null;renderBinds();updHints()}
function onPadBtn(i){
  if(rebind&&rebind.kind==='pad'&&rebind.a==='move'){const v=i===10?0:i===11?1:i>=12&&i<=15?2:i===1?-1:null;if(v===-1){rebind=null;renderBinds()}else if(v!=null)setMove(rebind.slot,v);return}
  if(rebind&&rebind.kind==='pad'){setBind('pad',rebind.a,rebind.slot,i);rebind=null;renderBinds();return}
  if(state==='play'){if(pIs(i,'pause'))openPause();else if(pIs(i,'ult'))fireUlt();else if(pIs(i,'boss'))summonBoss();else if(pIs(i,'sk1'))useSkill(0);else if(pIs(i,'sk2'))useSkill(1);else if(pIs(i,'sk3'))useSkill(2);return}
  const pv=!$('pause').hidden;if(state==='pause'&&pv&&pIs(i,'pause')){resume();return}
  if(state==='levelup'&&i===3){const rb=$('bReroll');if(!rb.hidden)rb.click();return}
  if(i===0){const ae=document.activeElement;if(ae&&ae.tagName==='BUTTON'&&ae.offsetParent){ae.click()}else navFocus(0,1)}
  else if(i===1){if(state==='pause'&&pv)resume();else{const vis=screens.find(id=>!$(id).hidden);const back={shop:'bShopBack',achs:'bAchBack',help:'bHelpBack',settings:'bSetBack',binds:'bBindBack',over:'bOvMenu'}[vis];if(back)$(back).click()}}
}
cv.addEventListener('pointerdown',e=>{if(pad.last){pad.last=0;updHints()}if(state!=='play'||joy.on)return;e.preventDefault();joy.on=true;joy.id=e.pointerId;joy.ox=joy.x=e.clientX;joy.oy=joy.y=e.clientY;try{cv.setPointerCapture(e.pointerId)}catch(_){}});
cv.addEventListener('pointermove',e=>{if(joy.on&&e.pointerId===joy.id){joy.x=e.clientX;joy.y=e.clientY}});
const joyEnd=e=>{if(e.pointerId===joy.id){joy.on=false;joy.id=null}};
cv.addEventListener('pointerup',joyEnd);cv.addEventListener('pointercancel',joyEnd);

/* ---------- GAME STATE ---------- */
let state='menu',G=null;
function newGame(){
  const P={x:0,y:0,r:14,hp:100,maxHp:100,oh:0,inv:0,fx:1,fy:0,lvl:1,xp:0,xpNext:5,moveT:0,still:0,idle:false,dash:null,
    w:{[(LV[S.lvSel||1]||LV[1]).start]:1},pas:{},inf:{dmg:0,hp:0},revive:perm('revive'),rerolls:perm('reroll'),shields:perm('shield'),shT:0};
  G={t:0,st:0,stage:Math.min(S.lvSel||1,S.unl||1),p:P,dnT:{},wEvo:{},mega:{},skills:[],ult:null,ultC:0,od:0,bh:null,ultFx:null,mut:0,
    orbs:null,gemStreak:0,bursts:[],enemies:[],bullets:[],ebul:[],gems:[],items:[],parts:[],texts:[],fx:[],mines:[],boomers:[],missiles:[],patches:[],turrets:[],strikes:[],
    drones:[],collectors:[],kills:0,stars:0,combo:0,comboT:0,maxCombo:0,comboMil:100,pending:0,shake:0,spawnAcc:0,miniNext:170,miniKills:0,ultGiven:false,
    main:null,minis:[],T:{},orbA:0,orbA2:0,laserA:0,dealt:0,noHitT:0,eventT:50,chestT:rnd(60,90),minuteT:0,flash:0,
    redWave:null,stageT:0,calm:3,dpsBuf:[],dpsAcc:0,dpsT:0,over:false,trailT:0};
  FBG=null;SPR.clear();if(perm('drone'))addMega('collector');
  recalc();P.hp=P.maxHp;buildSkillBar();
}
function recalc(){
  const P=G.p,ps=P.pas,lv=k=>ps[k]||0;const old=P.maxHp;
  P.maxHp=Math.round(100*Math.pow(1.12,lv('heart'))*(1+perm('hp')*.08)*Math.pow(1.05,P.inf.hp));
  if(P.maxHp>old&&G.t>0)P.hp+=P.maxHp-old;
  P.dmg=Math.pow(1.10,lv('might'))*(1+perm('dmg')*.05)*Math.pow(1.04,P.inf.dmg);
  P.cd=Math.pow(.92,lv('haste'));
  P.area=Math.pow(1.08,lv('area'));
  P.baseSpd=170*Math.pow(1.07,lv('boots'))*(1+perm('spd')*.04);
  P.mag=95*Math.pow(1.25,lv('magnet'))*(1+perm('mag')*.15);
  P.crit=.05+lv('crit')*.05;
  P.taken=Math.pow(.93,lv('armor'))*(1-perm('armor')*.03);
  P.multi=lv('multi');
  P.xpMul=Math.pow(1.08,lv('growth'))*(1+perm('xp')*.05);
  P.regenPct=lv('regen')*.0025+perm('regen')*.001;
  P.shMax=lv('shield')+perm('shield');
  P.luck=1+perm('luck')*.2;
}
function addMega(k){
  G.mega[k]=(G.mega[k]||0)+1;
  if(k==='drone')G.drones.push({x:G.p.x,y:G.p.y,t:rnd(0,1)});
  if(k==='collector')G.collectors.push({x:G.p.x,y:G.p.y,st:'seek',xp:0,stars:0,n:0,t:0,wa:Math.random()*TAU});
  if(k==='backup')G.p.revive++;
  if(G.mega.drone>=3)unlock('swarm');
}
const rateMul=()=>(G.p.idle?.8:1)*(G.od>0?2:1);

/* ---------- SPATIAL GRID ---------- */
const CELL=64;const grid=new Map();
function gkey(cx,cy){return cx*100003+cy}
function buildGrid(){grid.clear();for(const e of G.enemies){if(e.dead)continue;const k=gkey(Math.floor(e.x/CELL),Math.floor(e.y/CELL));let a=grid.get(k);if(!a){a=[];grid.set(k,a)}a.push(e)}}
function query(x,y,r,out){out.length=0;const x0=Math.floor((x-r)/CELL),x1=Math.floor((x+r)/CELL),y0=Math.floor((y-r)/CELL),y1=Math.floor((y+r)/CELL);
  for(let cx=x0;cx<=x1;cx++)for(let cy=y0;cy<=y1;cy++){const a=grid.get(gkey(cx,cy));if(a)for(const e of a)if(!e.dead)out.push(e)}return out}
const Q=[],Q2=[],Q3=[];

/* ---------- DIFFICULTY ---------- */
const stageHp=()=>Math.pow(1.6,G.stage-1);
const mutMul=()=>1+.8*G.mut+.15*G.mut*G.mut;
const lvlPow=()=>1+Math.max(0,G.p.lvl-35)*.03;
function hpMul(){const m=G.st/60;return (1+m*.4+m*m*.05)*stageHp()*lvlPow()}
function dmgMul(){const m=G.st/60;return (1+m*.11)*Math.pow(1.25,G.stage-1)*(1+Math.max(0,G.p.lvl-35)*.012)}
function spawnRate(){const t=G.st;return Math.min(22,(1.65+t*.034+(t>240?(t-240)*.025:0))*(1+(G.stage-1)*.32))}

/* ---------- SPAWNING ---------- */
function spawn(type,x,y,extra){
  const d=ET[type];const e={type,x,y,r:d.r,hp:d.hp*(d.boss?1:hpMul()),spd:d.spd*rnd(.9,1.1)*(1+(G.stage-1)*.06)*(1+G.mut*.04),dmg:d.dmg*dmgMul(),xp:d.xp*(1+(G.stage-1)*.6),col:d.col,g:d.g,
    kx:0,ky:0,vx:0,vy:0,flash:0,stun:0,frozen:0,daze:0,slow:0,orbCd:0,hitT:0,shootT:rnd(1.5,3),healT:rnd(1,3),dead:false,ph:Math.random()*TAU,pend:0,pendT:0,side:Math.random()<.5?-1:1,d};
  e.mut=0;if(!d.boss&&!d.flee&&!d.crate&&((extra&&extra.forceElite)||(G.st>60&&Math.random()<.025))){e.elite=1;e.hp*=3;e.r*=1.35;e.dmg*=1.3;e.xp*=4}
  if(!d.boss&&!d.flee&&!d.crate&&G.mut>0&&Math.random()<Math.min(.7,.3+.15*(G.mut-1))){const tier=1+Math.floor(Math.random()*G.mut);e.mut=tier;e.hp*=1+.6*tier;e.dmg*=1+.15*tier;e.spd*=1+.03*tier;e.xp*=1+.5*tier}
  if(extra)Object.assign(e,extra);e.maxHp=e.hp;G.enemies.push(e);return e;
}
function spawnPos(minR){
  const P=G.p,R0=minR||Math.hypot(W,H)/2+50;
  for(let i=0;i<10;i++){const a=Math.random()*TAU,r=R0+rnd(0,80),x=P.x+Math.cos(a)*r,y=P.y+Math.sin(a)*r;if(x*x+y*y<(ARENA-30)**2)return[x,y]}
  for(let i=0;i<20;i++){const a=Math.random()*TAU,r=Math.sqrt(Math.random())*(ARENA-40),x=Math.cos(a)*r,y=Math.sin(a)*r;if((x-P.x)**2+(y-P.y)**2>400*400)return[x,y]}
  const a=Math.atan2(-P.y,-P.x);return[P.x+Math.cos(a)*450,P.y+Math.sin(a)*450];
}
function pickType(){
  {const t=G.st,m=G.mut,L=lvd();const pool=[];for(const[k,t0,w]of L.ros){if(t>=t0||(m&&t0<=180)){let ww=k===L.fod?w/(1+m*.3):w+(t0>0?m*.3:0);if(G.dnT&&G.dnT[k]>0)ww*=.5;pool.push([k,ww])}}
   let sum=0;for(const p of pool)sum+=p[1];let r=Math.random()*sum;for(const p of pool){r-=p[1];if(r<=0)return p[0]}return L.fod}
  const t=G.st,s=G.stage,m=G.mut,pool=[['spam',10/(1+m*.3)]];
  if(t>25||s>1||m)pool.push(['scam',6]);
  if(t>95||s>1||m)pool.push(['chan',2+t/150+m*.3]);
  if(t>170||s>1||m>1)pool.push(['shoot',s>1?2:1.2]);
  if(t>180||s>1||m)pool.push(['ref',3]);
  if(t>230||s>1||m>1)pool.push(['kami',(s>1?3:2)+m*.5]);
  if(t>270||s>1||m>2)pool.push(['healer',s>1?1.2:.7]);
  let sum=0;for(const p of pool)sum+=p[1];let r=Math.random()*sum;for(const p of pool){r-=p[1];if(r<=0)return p[0]}return 'spam';
}
function contracts(dt){
  if(G.ct){const c=G.ct;c.t-=dt;
    const win=c.k==='nohit'?(c.t<=0&&!c.fail):c.prog>=c.need, lose=c.k==='nohit'?c.fail:c.t<=0;
    if(win){const rew=3+G.stage*2;G.stars+=rew;G.items.push({k:'chest',x:G.p.x+rnd(-60,60),y:G.p.y+rnd(-60,60)});SFX.ach();toastMsg('КОНТРАКТ ВЫПОЛНЕН','+'+rew+' ★ и сундук рядом');G.ct=null;G.ctT=rnd(70,100)}
    else if(lose){toastMsg('КОНТРАКТ ПРОВАЛЕН','Следующий позже');G.ct=null;G.ctT=rnd(60,90)}
    return}
  if(G.main||G.redWave||G.stageT>0)return;
  G.ctT=(G.ctT??60)-dt;if(G.ctT>0)return;
  const nCr=G.enemies.filter(e=>e.d.crate).length,ks=['kill','kill','nohit'];if(G.st>90)ks.push('elite');if(nCr>=4)ks.push('crate');
  const k=ks[Math.floor(Math.random()*ks.length)];
  if(k==='kill'){const need=Math.round(30+spawnRate()*20);G.ct={k,need,prog:0,t:40,T:40,txt:'убей '+need}}
  else if(k==='nohit')G.ct={k,need:1,prog:0,t:25,T:25,txt:'без урона 25с'};
  else if(k==='elite'){G.ct={k,need:1,prog:0,t:45,T:45,txt:'убей элиту'};for(let i=0;i<2;i++){const[x,y]=spawnPos();spawn(pickType(),x,y,{forceElite:1})}}
  else G.ct={k,need:3,prog:0,t:50,T:50,txt:'разбей 3 ящика'};
  toastMsg('КОНТРАКТ',G.ct.txt+' · награда: сундук');
}
function director(dt){
  contracts(dt);
  if(G.redWave||G.stageT>0)return;
  if(G.calm>0){G.calm-=dt;return}
  const t=G.st;
  const cap=G.main?240:Math.min(550,190+t*.6+G.stage*45+Math.max(0,G.p.lvl-35)*1.5);
  G.spawnAcc+=dt*spawnRate()*(G.main?.45:1);
  while(G.spawnAcc>=1){G.spawnAcc--;if(G.enemies.length<cap){const[x,y]=spawnPos(),ty=pickType();spawn(ty,x,y);if(ET[ty].pack){for(let i=1;i<ET[ty].pack;i++)spawn(ty,x+rnd(-40,40),y+rnd(-40,40));G.spawnAcc-=ET[ty].pack*.5}}}
  G.eventT-=dt;
  if(G.eventT<=0&&!G.main){G.eventT=rnd(40,55);
    const ev=Math.random(),P=G.p;
    if(ev<.4){ringSpawn(Math.min(70,20+Math.floor(t/12)+G.stage*6),t>200?lvd().fast:lvd().fod);toastMsg('РАССЫЛКА','Тебя окружают');}
    else if(ev<.7){const a=Math.random()*TAU,R=Math.hypot(W,H)/2+40;for(let i=0;i<14+t/18;i++){const b=a+rnd(-.3,.3),x=P.x+Math.cos(b)*(R+rnd(0,120)),y=P.y+Math.sin(b)*(R+rnd(0,120));if(x*x+y*y<ARENA*ARENA)spawn(lvd().fast,x,y,{spd:165})}toastMsg('РЕЙД СКАМЕРОВ','Летят с одной стороны');}
    else{let x=0,y=0;for(let i=0;i<20;i++){const a=Math.random()*TAU,r=rnd(520,720);x=G.p.x+Math.cos(a)*r;y=G.p.y+Math.sin(a)*r;if(x*x+y*y<(ARENA-150)**2)break}spawn('gold',x,y,{life:30});toastMsg('ЗОЛОТОЙ БОТ','Он на мини-карте, лови');}
  }
  G.crateT=(G.crateT??2)-dt;
  if(G.crateT<=0){G.crateT=rnd(14,22);let n=0;for(const e of G.enemies)if(e.d.crate)n++;
    for(let k=0;k<(n<6?4:1)&&n<14;k++)for(let i=0;i<20;i++){const a=Math.random()*TAU,r=Math.sqrt(Math.random())*(ARENA-100),x=Math.cos(a)*r,y=Math.sin(a)*r;if((x-G.p.x)**2+(y-G.p.y)**2>420*420){spawn('crate',x,y);n++;break}}}
  G.chestT-=dt;
  if(G.chestT<=0){G.chestT=rnd(80,115);if(G.items.filter(i=>i.k==='gchest').length<2){
    for(let i=0;i<30;i++){const a=Math.random()*TAU,r=Math.sqrt(Math.random())*(ARENA-120),x=Math.cos(a)*r,y=Math.sin(a)*r;if((x-G.p.x)**2+(y-G.p.y)**2>500*500){G.items.push({k:'gchest',x,y});toastMsg('СУНДУК НА КАРТЕ','Золотая стрелка покажет путь');break}}}}
  if(t>=G.miniNext){G.miniNext+=130;spawnMini()}
}
function ringSpawn(n,type){const P=G.p,R=Math.hypot(W,H)/2+30;for(let i=0;i<n;i++){const a=i/n*TAU,x=P.x+Math.cos(a)*R,y=P.y+Math.sin(a)*R;if(x*x+y*y<ARENA*ARENA)spawn(type,x,y)}}
function spawnMini(){
  const idx=G.miniKills+G.minis.length;const[x,y]=spawnPos();
  const m=spawn('mini',x,y,{hp:70*hpMul()*(1+idx*.25),name:lvd().minis[idx%3],bt:3,mode:0,dmg:24*dmgMul(),mini:true});
  m.maxHp=m.hp;G.minis.push(m);SFX.boss();toastMsg('МИНИ-БОСС',m.name+(G.ultGiven?'':' · несёт ульту'));
}
function mutate(){
  G.mut++;SFX.boss();G.shake=10;
  toastMsg('МУТАЦИЯ '+G.mut,'Волна мутантов. Теперь среди обычных ботов появляются прокачанные');
  ringSpawn(Math.min(50,20+G.mut*8),G.mut>1?lvd().fast:lvd().fod);
  if(G.mut>=3)unlock('mut3');
}
function summonBoss(){
  if(!G||G.main||G.redWave||G.stageT>0||G.st<SUMMON_T||state!=='play')return;
  const P=G.p,wl=Object.values(P.w).reduce((a,b)=>a+b,0),evo=Object.keys(G.wEvo).length;
  const hp=520*stageHp()*(1+G.st/300)*(1+.15*G.mut)*P.dmg*(1+wl*.06)*(1+evo*.18)*(1+G.drones.length*.05);
  const[x,y]=spawnPos(380);
  G.main=spawn('main',x,y,{hp,name:lvd().boss,bt:2.5,mode:0,dmg:34*dmgMul(),isMain:true,r:54,spiralA:0,spiralT:0});
  G.main.maxHp=hp;SFX.boss();G.shake=12;toastMsg('ГЛАВНЫЙ БОСС',G.main.name);
}

/* ---------- COMBAT ---------- */
function hurtEnemy(e,dmg,kx,ky,quiet,raw){
  if(e.dead)return;
  let d=raw?dmg:dmg*G.p.dmg,crit=false;if(e.d.armor&&!raw)d*=1-e.d.armor;
  if(!raw&&Math.random()<G.p.crit){d*=2.2;crit=true}
  if(e.frozen>0)d*=1.25;
  const real=Math.min(d,Math.max(0,e.hp));e.hp-=d;G.dealt+=real;G.dpsAcc+=real;e.flash=.07;e.hitT=.1;
  if(G.od>0)heal(d*.01,true);
  const kb=e.d.crate?0:e.d.boss?.05:(e.type==='chan'?.4:1);e.kx+=kx*kb;e.ky+=ky*kb;
  if(S.set.nums&&(!quiet||crit)&&G.texts.length<45)G.texts.push({x:e.x+rnd(-6,6),y:e.y-e.r,v:dnum(d),t:.7,crit});
  if(!quiet)SFX.hit();
  if(e.hp<=0)killEnemy(e);
}
function killEnemy(e,noDrop){
  if(e.dead)return;
  e.dead=true;G.kills++;S.total++;if(e.bhT>0&&!e.d.boss){G.dnT=G.dnT||{};G.dnT[e.type]=10}
  if(G.ct&&G.ct.k==='kill'&&!e.d.crate)G.ct.prog++;if(G.ct&&G.ct.k==='elite'&&e.elite)G.ct.prog++;if(G.ct&&G.ct.k==='crate'&&e.d.crate)G.ct.prog++;
  G.combo++;G.comboT=2;if(G.combo>G.maxCombo)G.maxCombo=G.combo;
  if(G.fx.length<140&&!e.d.boss)G.fx.push({k:'pop',x:e.x,y:e.y,R:e.r*2.2,t:0,d:.28,col:e.elite?'#ffd700':e.col});
  if(G.combo>=G.comboMil){const rew=Math.max(1,Math.floor(G.comboMil/150));G.stars+=rew;toastMsg('КОМБО ×'+G.comboMil,'+'+rew+' ★');G.comboMil+=G.comboMil<300?100:200}
  if(G.ult&&!(G.od>0||G.bh||G.ultFx))G.ultC=Math.min(1,G.ultC+(1/ULT[G.ult].need)*(1+(G.mega.ultamp||0)*.3)*(1+perm('ultc')*.1));
  SFX.kill();
  const n=e.d.boss?30:5;
  if(G.parts.length<[140,300,450][S.set.gfx])for(let i=0;i<n;i++){const a=Math.random()*TAU,s=rnd(40,e.d.boss?400:180);G.parts.push({x:e.x,y:e.y,vx:Math.cos(a)*s,vy:Math.sin(a)*s,t:rnd(.3,.6),col:e.col,s:rnd(2,4)})}
  if(!noDrop){
    if(e.type!=='gold')dropGem(e.x,e.y,e.xp);
    if(e.d.crate){const L=G.p.luck||1;if(Math.random()<.35*L)G.items.push({k:'coin',x:e.x+rnd(-10,10),y:e.y+rnd(-10,10),v:1});if(Math.random()<.12)G.items.push({k:'heart',x:e.x,y:e.y});else if(Math.random()<.06)G.items.push({k:'magnet',x:e.x,y:e.y});
      if(G.parts.length<[140,300,450][S.set.gfx])for(let i=0;i<10;i++){const a=Math.random()*TAU,sp=rnd(60,220);G.parts.push({x:e.x,y:e.y,vx:Math.cos(a)*sp,vy:Math.sin(a)*sp,t:rnd(.4,.8),col:i%2?'#8fa6e8':'#ffd27a',s:rnd(3,5)})}}
    if(e.elite){for(let i=0;i<3;i++)G.items.push({k:'coin',x:e.x+rnd(-20,20),y:e.y+rnd(-20,20),v:1});if(Math.random()<.1)G.items.push({k:'chest',x:e.x,y:e.y});G.shake=Math.max(G.shake,4)}
    if(Math.random()<.01*G.p.luck)G.items.push({k:'coin',x:e.x+rnd(-8,8),y:e.y+rnd(-8,8),v:1});
    if(Math.random()<.0016)G.items.push({k:'heart',x:e.x,y:e.y});
    if(Math.random()<.0012)G.items.push({k:'magnet',x:e.x,y:e.y});
    if(G.ult&&Math.random()<.0008)G.items.push({k:'cell',x:e.x,y:e.y});
  }
  if(e.d.split&&!G.redWave){for(let i=0;i<(e.d.nchild||2);i++)spawn(e.d.child||'refm',e.x+rnd(-12,12),e.y+rnd(-12,12))}
  if(e.d.kami&&!noDrop&&!G.redWave)kamiBlast(e);
  if(e.type==='gold'){for(let i=0;i<10;i++)G.items.push({k:'coin',x:e.x+rnd(-40,40),y:e.y+rnd(-40,40),v:1});unlock('gold');toastMsg('ЗОЛОТО','+10 ★ разлетелись вокруг')}
  if(e.mini){
    SFX.boom();G.shake=14;G.flash=.25;G.minis=G.minis.filter(m=>m!==e);G.miniKills++;
    const rew=3+G.stage*2;G.stars+=rew;
    if(!G.ultGiven){G.ultGiven=true;G.items.push({k:'ultchest',x:e.x,y:e.y});toastMsg('МИНИ-БОСС ПОВЕРЖЕН','Он уронил ядро ульты, подбери')}
    else{G.items.push({k:'chest',x:e.x,y:e.y});toastMsg('МИНИ-БОСС ПОВЕРЖЕН','+'+rew+' ★, сундук и сердце')}
    G.items.push({k:'heart',x:e.x+30,y:e.y});
    unlock('mini1');if(G.miniKills>=5)unlock('mini5');
  }
  if(e.isMain)stageClear(e);
}
function kamiBlast(e){G.fx.push({k:'boom',x:e.x,y:e.y,R:70,t:0,d:.3,col:'#ff8a3d'});SFX.boom();
  const P=G.p;if((P.x-e.x)**2+(P.y-e.y)**2<(70+P.r)**2)hurtPlayer(e.dmg*(e.daze>0?.5:1),false,e)}
function stageClear(e){
  SFX.ult();G.shake=26;G.flash=.6;G.main=null;
  G.redWave={x:e.x,y:e.y,r:0};G.ebul.length=0;
  const rew=12*G.stage+8;G.stars+=rew;
  if(G.stage>=1)unlock('stage2');if(G.stage>=2)unlock('stage3');if(G.stage>=4)unlock('stage5');
  G.items.push({k:'chest',x:e.x,y:e.y});
  if(!G.ultGiven){G.ultGiven=true;G.items.push({k:'ultchest',x:e.x+40,y:e.y})}
  toastMsg('УРОВЕНЬ '+G.stage+' ПРОЙДЕН','+'+rew+' ★. Красная волна чистит арену');G.calm=99;
  if(G.stage>S.best.stage)S.best.stage=G.stage;
  G.stageT=2;
}
function levelComplete(){const L=G.stage;S.unl=Math.max(S.unl||1,Math.min(LVN,L+1));S.clr=S.clr||{};S.clr[L]=1;if(L<LVN)S.lvSel=L+1;gameOver(true)}
function nextStage(){G.stage++;G.st=0;G.miniNext=170;G.calm=6;G.eventT=50;G.p.hp=G.p.maxHp;toastMsg('УРОВЕНЬ '+G.stage,'Мобы крепче в '+stageHp().toFixed(1)+' раза')}
function dropGem(x,y,v){
  if(G.gems.length>500){const g=G.gems[(Math.random()*G.gems.length)|0];g.v+=v;return}
  G.gems.push({x,y,v,m:false,sp:0,age:0});
}
function heal(amt,quiet){const P=G.p;const room=P.maxHp-P.hp;if(amt<=room)P.hp+=amt;else{P.hp=P.maxHp;P.oh=Math.min(P.maxHp*.4,P.oh+(amt-room))}}
function vibS(){return S.set.vib===false?0:(S.set.vibS??1)}
function buzz(frac,dead){const vs=vibS();if(!vs)return;const k=vs*(dead?1:Math.min(1,.4+frac*3)),ms=dead?650:Math.round(130+Math.min(1,frac*3)*350);if(pad.idx>=0)padRumble(ms,k);else if(IS_TOUCH&&navigator.vibrate){try{navigator.vibrate(dead?[120,60,260]:Math.round(ms*k))}catch(e){}}}
function hurtPlayer(d,raw,src){
  const P=G.p;if(G.over||G.redWave||G.dying)return;
  if(!raw){if(P.inv>0)return;if(G.ct&&G.ct.k==='nohit'&&!P.shields)G.ct.fail=1;
    if(P.shields>0){P.shields--;P.inv=.4;buzz(.02);G.fx.push({k:'wave',x:P.x,y:P.y,R:60,t:0,d:.3,col:'#4fd1ff'});SFX.shield();return}
    if(src&&P.w.spikes&&!src.dead){const L=P.w.spikes,ev=G.wEvo.spikes,pc=ev?.8:[0,.3,.4,.5,.6,.7][L];hurtEnemy(src,d*pc*.3*(ev?2:1),(src.x-P.x)*2,(src.y-P.y)*2);d*=1-pc;G.fx.push({k:'spk',x:P.x,y:P.y,t:0,d:.25})}
    d*=P.taken*(G.od>0?.5:1)*(P.idle?.9:1);P.inv=.5;G.shake=Math.max(G.shake,7);G.noHitT=0;SFX.hurt()}
  if(P.oh>0){const a=Math.min(P.oh,d);P.oh-=a;d-=a}
  P.hp-=d;if(d>0)buzz(d/P.maxHp,P.hp<=0&&!(P.revive>0));
  if(P.hp<=0){
    if(P.revive>0){P.revive--;P.hp=P.maxHp*.6;P.inv=2.5;purgeScreen();toastMsg('БЭКАП ВОССТАНОВЛЕН','Бот перезапущен')}
    else gameOver();
  }
}
function purgeScreen(){G.flash=.5;G.shake=14;SFX.boom();
  for(const e of G.enemies){if(e.dead||e.d.boss)continue;if(Math.abs(e.x-G.p.x)<W/2+80&&Math.abs(e.y-G.p.y)<H/2+80)killEnemy(e)}G.ebul.length=0}

/* smart targeting: threat-weighted, avoids overkill, leads moving targets */
function pickTarget(x,y,range,dmg,skip){
  let best=null,bs=Infinity,fb=null,fbs=Infinity;const P=G.p,r2=range*range;
  for(const e of G.enemies){if(e.dead||(skip&&skip.has(e)))continue;
    const dx=e.x-x,dy=e.y-y,d2=dx*dx+dy*dy;if(d2>r2)continue;
    let s=Math.sqrt(d2);const pd=Math.hypot(e.x-P.x,e.y-P.y);
    if(pd<85)s*=.35;else if(pd<150)s*=.7;
    if(e.d.ranged||e.d.healer)s*=.55;if(e.d.kami)s*=.45;if(e.d.boss)s*=.8;if(e.d.flee)s*=.6;if(e.d.crate)s*=4;if(e.elite)s*=.8;
    if(s<fbs){fbs=s;fb=e}
    if(e.pend>=e.hp&&!e.d.boss)continue;if(e.pendN)s*=1+Math.min(5,e.pendN*1.2);
    if(s<bs){bs=s;best=e}}
  const t=best||(fb&&(fb.d.boss||!dmg)?fb:null);if(t){t.pend+=dmg*P.dmg*(1-(t.d.armor||0));t.pendN=(t.pendN||0)+1;t.pendT=.45}return t;
}
function freeA(){const P=G.p;if(P.mv)return Math.atan2(P.fy,P.fx);G.aimN=(G.aimN||0)+1;return G.aimN*2.399963}
function leadAngle(x,y,e,spd){let tx=e.x,ty=e.y;for(let i=0;i<2;i++){const t=Math.hypot(tx-x,ty-y)/spd;tx=e.x+e.vx*t;ty=e.y+e.vy*t}return Math.atan2(ty-y,tx-x)}
function nearest(x,y,maxD,skip){let best=null,bd=maxD*maxD;for(const e of G.enemies){if(e.dead||(skip&&skip.has(e)))continue;const d=(e.x-x)**2+(e.y-y)**2;if(d<bd){bd=d;best=e}}return best}

/* ---------- WEAPONS ---------- */
function shootBan(x,y,dmg,evo,col,r,pierce,skip){
  const spd=540,tg=pickTarget(x,y,560,dmg,skip);
  const a=tg?leadAngle(x,y,tg,spd):freeA();
  if(tg&&skip)skip.add(tg);
  G.bullets.push({x,y,vx:Math.cos(a)*spd,vy:Math.sin(a)*spd,r,dmg,pierce,t:1.1,hit:new Set(),evo,col});
}
function tick(k,dt,period){G.T[k]=(G.T[k]||0)-dt;if(G.T[k]<=0){G.T[k]+=period;if(G.T[k]<0)G.T[k]=period*.5;return true}return false}
function weapons(dt){
  const P=G.p,w=P.w,R=rateMul(),wdt=dt*R;
  if(w.shotgun){const L=w.shotgun,evo=G.wEvo.shotgun;
    if(tick('shotgun',wdt,(1.35-L*.07)*P.cd)){const tg=pickTarget(P.x,P.y,330,1,null);const a=tg?Math.atan2(tg.y-P.y,tg.x-P.x):freeA();const n=(4+L+(L>=3?1:0)+P.multi*2)*(evo?2:1),dmg=(.75+L*.22+(L>=4?.3:0))*(evo?1.2:1);
      for(let i=0;i<n;i++){const b=a+rnd(-.32,.32),sp=rnd(430,560);G.bullets.push({x:P.x,y:P.y,vx:Math.cos(b)*sp,vy:Math.sin(b)*sp,r:3.5,dmg,pierce:evo?2:1,t:.5,hit:new Set(),evo:false,col:'#ffd27a'})}SFX.shoot()}}
  if(w.rail){const L=w.rail,evo=G.wEvo.rail;
    if(tick('rail',wdt,(2.1-L*.12-(L>=3?.2:0))*P.cd)){const n=1+(L>=2?1:0)+(L>=5?1:0)+P.multi,dmg=(3+L*1.2)*(evo?1.6:1),used=new Set();
      G.bursts.push({left:n,gap:.1,t:0,fire:()=>{const P=G.p;const tg=pickTarget(P.x,P.y,900,dmg,null);const a=tg?Math.atan2(tg.y-P.y,tg.x-P.x):freeA();G.bullets.push({x:P.x,y:P.y,vx:Math.cos(a)*1300,vy:Math.sin(a)*1300,r:6,dmg,pierce:99,t:.8,hit:new Set(),evo,col:'#a8e6ff',rail:1});G.shake=Math.max(G.shake,2);tone(1400,.12,{type:'sawtooth',vol:.05,slide:-1100,lp:3000,key:'rail',gap:.06})}})}}
  if(w.ban){const L=w.ban,evo=G.wEvo.ban;
    if(tick('ban',wdt,(.95-L*.05)*P.cd*(evo?.75:1))){
      const n=1+(L>=2?1:0)+(L>=4?1:0)+P.multi,dmg=(1+(L-1)*.3+(L>=5?.5:0))*(evo?1.7:1);
      G.bursts.push({left:n,gap:.08,t:0,fire:()=>{shootBan(G.p.x,G.p.y,dmg,evo,WD.ban.col,evo?9:5,evo?99:(L>=4?2:1),null);SFX.shoot()}})}}
  if(w.orbit){const L=w.orbit,evo=G.wEvo.orbit;const n=[0,2,3,4,4,6][L];const rad=54*Math.min(P.area,1.15);const dmg=(.8+(L>=2?.4:0)+L*.15)*(evo?1.5:1);
    G.orbA+=wdt*(2.8+(L>=2?.8:0))/P.cd;if(evo)G.orbA2-=wdt*3.4/P.cd;
    const rings=evo?[[G.orbA,rad,n],[G.orbA2,rad+30,n]]:[[G.orbA,rad,n]];G.orbs=[];
    for(const[ang,rd,cnt]of rings)for(let i=0;i<cnt;i++){const a=ang+i/cnt*TAU,ox=P.x+Math.cos(a)*rd,oy=P.y+Math.sin(a)*rd;G.orbs.push([ox,oy]);
      query(ox,oy,30,Q);for(const e of Q){if(e.orbCd>0)continue;if((e.x-ox)**2+(e.y-oy)**2<(e.r+11)**2){e.orbCd=.35*P.cd/R;const k=Math.atan2(e.y-P.y,e.x-P.x);hurtEnemy(e,dmg,Math.cos(k)*150,Math.sin(k)*150)}}}
  }else G.orbs=null;
  if(w.wave){const L=w.wave,evo=G.wEvo.wave;
    if(tick('wave',wdt,(3.4-(L>=3?.6:0)-L*.15)*P.cd)){
      const rad=(110+L*20)*P.area*(evo?1.25:1),dmg=(1.5+L*.6)*(evo?1.5:1),push=L>=4?380:240;
      const fire=delay=>G.fx.push({k:'wave',x:P.x,y:P.y,R:rad,t:0,d:.45,delay,col:evo?'#ffb547':WD.wave.col,hit:{dmg,push,evo,R:rad}});
      fire(0);if(L>=5)fire(.35);SFX.wave()}}
  if(w.zap){const L=w.zap,evo=G.wEvo.zap;
    if(tick('zap',wdt,(2.3-(L>=4?.5:0)-L*.1)*P.cd)){
      const jumps=2+(L>=2?1:0)+(L>=4?1:0)+(L>=5?2:0),dmg=(1.8+L*.4+(L>=3?.8:0)+(L>=5?.8:0));
      let any=false;const used=new Set();
      for(let c=0;c<(evo?3:1);c++){const hit=new Set();let tg=pickTarget(P.x,P.y,380,dmg,used);const pts=[[P.x,P.y]];
        for(let j=0;j<=jumps&&tg;j++){hit.add(tg);used.add(tg);pts.push([tg.x,tg.y]);const tx=tg.x,ty=tg.y;hurtEnemy(tg,dmg,0,0);tg.stun=Math.max(tg.stun,.15);any=true;tg=nearest(tx,ty,150*P.area,hit)}
        if(pts.length>1)G.fx.push({k:'zap',pts,t:0,d:.22})}
      if(any)SFX.zap()}}
  if(w.mine){const L=w.mine;
    if(tick('mine',wdt,(2.4-(L>=4?.6:0)-L*.1)*P.cd)){const n=1+(L>=5?1:0)+P.multi;
      for(let i=0;i<n&&G.mines.length<18;i++){const a=Math.random()*TAU,r=rnd(70,200)*Math.min(P.area,1.3);G.mines.push(mkMine(P.x+Math.cos(a)*r,P.y+Math.sin(a)*r))}}}
  for(const m of G.mines){m.arm-=dt;m.life-=dt;m.ph+=dt*6;
    if(m.arm<=0){query(m.x,m.y,34,Q);if(Q.some(e=>(e.x-m.x)**2+(e.y-m.y)**2<(e.r+14)**2)||m.life<=0)explodeMine(m)}}
  G.mines=G.mines.filter(m=>!m.done);
  if(w.aura){const L=w.aura,evo=G.wEvo.aura;G.auraR=(70+L*10+(L>=3?12:0)+(L>=5?12:0))*Math.min(P.area,1.35);
    if(tick('aura',wdt,(.55-(L>=4?.12:0))*P.cd)){const dmg=(.35+L*.18+(L>=2?.2:0)+(L>=5?.3:0))*(evo?2:1);
      query(P.x,P.y,G.auraR+20,Q);for(const e of Q.slice()){if((e.x-P.x)**2+(e.y-P.y)**2<(G.auraR+e.r)**2){hurtEnemy(e,dmg,0,0,true);if(evo)e.slow=.6}}}}
  else G.auraR=0;
  if(w.boomer){const L=w.boomer,evo=G.wEvo.boomer;
    if(tick('boomer',wdt,(1.7-L*.1)*P.cd)){const n=1+(L>=3?1:0)+(L>=5?1:0)+P.multi+(evo?2:0),dmg=(1.6+L*.45)*(evo?1.6:1),range=(240+(L>=4?60:0))*P.area,used=new Set();
      let i=0;G.bursts.push({left:n,gap:.12,t:0,fire:()=>{const P=G.p;const tg=pickTarget(P.x,P.y,range+80,dmg,null);const a=tg?Math.atan2(tg.y-P.y,tg.x-P.x):freeA()+(i++)*TAU/n;
        G.boomers.push({x:P.x,y:P.y,a,spd:(L>=4?620:520),dist:0,range,back:false,hit:new Set(),dmg,r:evo?16:11,spin:0});SFX.shoot()}})}}
  if(w.laser){const L=w.laser,evo=G.wEvo.laser;const n=[0,1,1,2,2,3][L]+(evo?2:0);G.laserN=n;G.laserLen=(240+L*40)*P.area;G.laserA+=dt*(3.4+L*.25)*(R>1?1.3:1);
    if(tick('laser',wdt,.05)){const hit=new Set(),dmg=(1.3+L*.5)*(evo?1.6:1),len=G.laserLen;
      for(let b=0;b<n;b++){const a=G.laserA+b/n*TAU,cx=Math.cos(a),cy=Math.sin(a);
        for(let s=30;s<=len;s+=36){query(P.x+cx*s,P.y+cy*s,26,Q);for(const e of Q){if(hit.has(e))continue;const ex=e.x-P.x,ey=e.y-P.y,proj=ex*cx+ey*cy;if(proj<0||proj>len)continue;if(Math.abs(ex*cy-ey*cx)<e.r+12){hit.add(e);if(G.t-(e.lz||-9)<.22)continue;e.lz=G.t;e.slow=Math.max(e.slow,1.2);if(e.d.ranged||e.d.healer){e.shootT=Math.max(e.shootT,1.5);e.healT=Math.max(e.healT,1.5)}if(evo&&!e.d.boss)e.stun=Math.max(e.stun,.25);hurtEnemy(e,dmg,0,0,true);if(G.parts.length<[140,300,450][S.set.gfx]&&Math.random()<.4)G.parts.push({x:e.x,y:e.y,vx:rnd(-80,80),vy:rnd(-80,80),t:.3,col:evo?'#ffb547':'#ff8aa5',s:3})}}}}}}
  else G.laserN=0;
  if(w.missile){const L=w.missile,evo=G.wEvo.missile;G.mslPer=1+(L>=2?1:0)+(L>=4?1:0)+P.multi;
    if(G.missiles.filter(o=>o.orb).length<G.mslPer*3||pickTarget(P.x,P.y,620,0,null))if(tick('missile',wdt,(2.4-L*.12-(L>=5?.3:0))*P.cd)){const n=1+(L>=2?1:0)+(L>=4?1:0)+P.multi,dmg=2.5+L*.8+(L>=4?1:0),used=new Set();
      G.bursts.push({left:n,gap:.13,t:0,fire:()=>{const P=G.p;const tg=pickTarget(P.x,P.y,620,dmg,null);const a=freeA()+rnd(-1.2,1.2);
        G.missiles.push({x:P.x,y:P.y,a,spd:200,tg,dmg,R:(50+(L>=3?15:0))*P.area,t:3,evo});tone(260,.12,{type:'square',vol:.04,slide:300,lp:1500,key:'ms',gap:.08})}})}}
  if(w.trail){const L=w.trail,evo=G.wEvo.trail;
    if(!P.idle&&P.moving){G.trailT-=wdt;if(G.trailT<=0){G.trailT=.13;G.patches.push({x:P.x,y:P.y,R:(20+L*2+(L>=4?6:0))*P.area*(evo?1.5:1),life:2.4+(L>=3?.6:0)+(L>=5?.6:0),t:0,dmg:.3+L*.15+(L>=5?.2:0),evo})}}}
  if(G.patches.length){const doTick=tick('patch',wdt,.3*P.cd);
    for(const p of G.patches){p.t+=dt;if(doTick){query(p.x,p.y,p.R+20,Q);for(const e of Q.slice()){if((e.x-p.x)**2+(e.y-p.y)**2<(p.R+e.r*.5)**2){hurtEnemy(e,p.dmg,0,0,true);if(p.evo)e.slow=.5}}}}
    G.patches=G.patches.filter(p=>p.t<p.life);if(G.patches.length>90)G.patches.splice(0,G.patches.length-90)}
  if(w.ping){const L=w.ping,evo=G.wEvo.ping,n=1+(L>=3?1:0)+(L>=5?1:0)+(evo?2:0);
    if(tick('ping',wdt,(4.2-L*.25-(L>=3?.4:0))*P.cd)){const used=new Set();for(let i=0;i<n;i++){let b=null,bh=0;for(const e of G.enemies){if(e.dead||used.has(e)||e.d.crate)continue;if((e.x-P.x)**2+(e.y-P.y)**2>520*520)continue;if(e.hp>bh){bh=e.hp;b=e}}if(!b)break;used.add(b);G.strikes.push({e:b,x:b.x,y:b.y,t:0,R:(48+(L>=4?16:0))*P.area*(evo?1.5:1),dmg:5+L*2.5+(L>=2?2:0)+(L>=5?4:0),evo})}}}
  if(G.strikes.length){for(const k of G.strikes){k.t+=wdt;if(!k.e.dead){k.x=k.e.x;k.y=k.e.y}if(k.t>=.6&&!k.done){k.done=1;blast(k.x,k.y,k.R,k.dmg,'#c7a6ff');if(k.evo){query(k.x,k.y,k.R,Q2);for(const e of Q2)e.daze=Math.max(e.daze||0,1.2)}}}G.strikes=G.strikes.filter(k=>!k.done)}
  if(w.turret){const L=w.turret,evo=G.wEvo.turret,max=1+(L>=3?1:0)+(L>=5?1:0)+(evo?1:0);
    if(tick('turret',wdt,(9-L*.6-(L>=4?1:0))*P.cd)){if(G.turrets.length>=max)G.turrets.shift();const a=Math.random()*TAU;G.turrets.push({x:P.x+Math.cos(a)*50,y:P.y+Math.sin(a)*50,life:evo?16:10,t:0,ft:0,a:0});beep(400,.12,'square',.08,200)}
    for(const tu of G.turrets){tu.life-=dt;tu.ft-=wdt;if(tu.ft<=0){tu.ft=(.55/(evo?2:1))*P.cd;const dmg=.6+L*.2+(L>=5?.3:0);const tg=pickTarget(tu.x,tu.y,420,dmg,null);if(tg){const a=leadAngle(tu.x,tu.y,tg,520);tu.a=a;G.bullets.push({x:tu.x,y:tu.y,vx:Math.cos(a)*520,vy:Math.sin(a)*520,r:4,dmg,pierce:1,t:1,hit:new Set(),col:'#9be15d'})}}}
    G.turrets=G.turrets.filter(t=>t.life>0)}
  // MEGA drones
  const dn=G.drones.length;
  G.drones.forEach((d,i)=>{const a=G.t*1.4+i/dn*TAU,tx=P.x+Math.cos(a)*62,ty=P.y+Math.sin(a)*62;d.x+=(tx-d.x)*Math.min(1,dt*6);d.y+=(ty-d.y)*Math.min(1,dt*6);
    d.t-=wdt;if(d.t<=0){d.t=1.05*P.cd;shootBan(d.x,d.y,.6+(w.ban||0)*.15,false,'#7dffb2',4,1,null)}});
  for(const c of G.collectors)collectorAI(c,dt);
}
function updateProjectiles(dt){
  const P=G.p,bdt=dt*rateMul();
  for(const b of G.bursts){b.t-=bdt;while(b.t<=0&&b.left>0){b.fire();b.left--;b.t+=b.gap}}G.bursts=G.bursts.filter(b=>b.left>0);
  for(const b of G.boomers){b.spin+=dt*18;
    if(!b.back){const s=b.spd*dt;b.x+=Math.cos(b.a)*s;b.y+=Math.sin(b.a)*s;b.dist+=s;if(b.dist>=b.range){b.back=true;b.hit.clear()}}
    else{const dx=P.x-b.x,dy=P.y-b.y,d=Math.hypot(dx,dy)||1;b.spd=Math.min(900,b.spd+600*dt);b.x+=dx/d*b.spd*dt;b.y+=dy/d*b.spd*dt;if(d<20)b.done=true}
    query(b.x,b.y,b.r+30,Q);for(const e of Q){if(b.hit.has(e))continue;if((e.x-b.x)**2+(e.y-b.y)**2<(e.r+b.r)**2){b.hit.add(e);hurtEnemy(e,b.dmg,Math.cos(b.a)*80,Math.sin(b.a)*80)}}}
  G.boomers=G.boomers.filter(b=>!b.done);
  for(const m of G.missiles){m.t-=dt;m.spd=Math.min(480,m.spd+500*dt);
    if(!m.tg||m.tg.dead)m.tg=nearest(m.x,m.y,500,null);
    if(!m.tg){const per=G.mslPer||1;if(!m.orb){const no=G.missiles.filter(o=>o.orb).length;if(no<per*3){m.orb=1;m.oa=Math.random()*TAU}}
      if(m.orb){m.t=Math.max(m.t,1.5);m.oa+=dt*2.6;const P=G.p,ri=G.missiles.filter(o=>o.orb).indexOf(m),ring=50+Math.floor(ri/Math.max(1,per))*18,tx=P.x+Math.cos(m.oa+ri*1.3)*ring,ty=P.y+Math.sin(m.oa+ri*1.3)*ring,want=Math.atan2(ty-m.y,tx-m.x);let da=want-m.a;while(da>Math.PI)da-=TAU;while(da<-Math.PI)da+=TAU;m.a+=Math.max(-10*dt,Math.min(10*dt,da));m.spd=Math.min(m.spd,260+Math.hypot(tx-m.x,ty-m.y));m.x+=Math.cos(m.a)*m.spd*dt;m.y+=Math.sin(m.a)*m.spd*dt;continue}}
    else if(m.orb){m.orb=0;m.t=3;m.spd=380}
    if(m.tg){const want=Math.atan2(m.tg.y-m.y,m.tg.x-m.x);let da=want-m.a;while(da>Math.PI)da-=TAU;while(da<-Math.PI)da+=TAU;m.a+=Math.max(-7*dt,Math.min(7*dt,da))}
    m.x+=Math.cos(m.a)*m.spd*dt;m.y+=Math.sin(m.a)*m.spd*dt;
    if(G.parts.length<[140,300,450][S.set.gfx]&&Math.random()<.6)G.parts.push({x:m.x,y:m.y,vx:rnd(-20,20),vy:rnd(-20,20),t:.3,col:'#ff9f43',s:2.5});
    query(m.x,m.y,40,Q);if(m.t<=0||Q.some(e=>(e.x-m.x)**2+(e.y-m.y)**2<(e.r+6)**2)){m.done=true;blast(m.x,m.y,m.R,m.dmg,'#ff9f43');
      if(m.evo)for(let i=0;i<3;i++){const a=i/3*TAU+rnd(0,1);blast(m.x+Math.cos(a)*m.R,m.y+Math.sin(a)*m.R,m.R*.6,m.dmg*.5,'#ffcf5a')}}}
  G.missiles=G.missiles.filter(m=>!m.done);
}
function blast(x,y,R,dmg,col){G.fx.push({k:'boom',x,y,R,t:0,d:.25,col});SFX.boom();query(x,y,R+30,Q2);for(const e of Q2.slice()){const dx=e.x-x,dy=e.y-y,d=Math.hypot(dx,dy)||1;if(d<R+e.r)hurtEnemy(e,dmg,dx/d*150,dy/d*150,true)}}
function collectorAI(c,dt){
  const P=G.p,spd=330,PR=60;c.t-=dt;
  if(c.t<=0||!c.tgt){c.t=.4;
    const cells=new Map();
    for(const g of G.gems){if(g.got||g.m)continue;if((g.x-P.x)**2+(g.y-P.y)**2>1000*1000)continue;const k=Math.floor(g.x/120)*10007+Math.floor(g.y/120);let o=cells.get(k);if(!o){o={v:0,sx:0,sy:0,n:0};cells.set(k,o)}o.v+=g.v;o.sx+=g.x;o.sy+=g.y;o.n++}
    for(const it of G.items){if(it.k!=='coin'||it.got)continue;const k=Math.floor(it.x/120)*10007+Math.floor(it.y/120);let o=cells.get(k);if(!o){o={v:0,sx:0,sy:0,n:0};cells.set(k,o)}o.v+=6;o.sx+=it.x;o.sy+=it.y;o.n++}
    let best=null,bs=0;
    for(const o of cells.values()){const x=o.sx/o.n,y=o.sy/o.n;const dd=Math.hypot(x-c.x,y-c.y);let taken=false,closer=false;for(const z of G.collectors){if(z===c)continue;if(z.tgt&&Math.hypot(z.tgt[0]-x,z.tgt[1]-y)<220)taken=true;if(Math.hypot(z.x-x,z.y-y)<dd-40)closer=true}const sc=o.v/(dd+160)*(taken?.08:1)*(closer?.3:1);if(sc>bs){bs=sc;best=[x,y]}}
    c.tgt=best}
  for(const z of G.collectors){if(z===c)continue;const sx=c.x-z.x,sy=c.y-z.y,sd=Math.hypot(sx,sy);if(sd<70&&sd>0){c.x+=sx/sd*(70-sd)*dt*4;c.y+=sy/sd*(70-sd)*dt*4;if(c.tgt&&z.tgt&&Math.hypot(c.tgt[0]-z.tgt[0],c.tgt[1]-z.tgt[1])<150&&G.collectors.indexOf(c)>G.collectors.indexOf(z))c.t=0}}
  let tx,ty;if(c.tgt){tx=c.tgt[0];ty=c.tgt[1]}else{c.wa+=dt*.7;tx=P.x+Math.cos(c.wa)*200;ty=P.y+Math.sin(c.wa)*200}
  let got=0;
  for(const g of G.gems){if(!g.got&&(g.x-c.x)**2+(g.y-c.y)**2<PR*PR){g.got=true;gainXp(g.v);got++}}
  for(const it of G.items){if(it.k==='coin'&&!it.got&&(it.x-c.x)**2+(it.y-c.y)**2<PR*PR){it.got=true;G.stars+=it.v;SFX.coin()}}
  if(got){c.n=(c.n||0)+got;SFX.gem(c.n%30);if(G.parts.length<[140,300,450][S.set.gfx])G.parts.push({x:c.x,y:c.y,vx:0,vy:-40,t:.4,col:'#7dffb2',s:3})}
  const dx=tx-c.x,dy=ty-c.y,d=Math.hypot(dx,dy)||1;
  if(c.tgt&&d<20)c.t=0;
  c.x+=dx/d*Math.min(d,spd*dt);c.y+=dy/d*Math.min(d,spd*dt);c.a=Math.atan2(dy,dx);
}
function mkMine(x,y,child){const L=G.p.w.mine||1;return{x,y,arm:child?.2:.4,life:child?3:14,ph:0,R:(70+(L>=3?20:0))*G.p.area*(child?.7:1),dmg:(4+L*1.4+(L>=2?1.2:0))*(G.wEvo.mine?1.4:1)*(child?.6:1),child:!!child,done:false}}
function explodeMine(m){m.done=true;G.fx.push({k:'boom',x:m.x,y:m.y,R:m.R,t:0,d:.3});G.fx.push({k:'wave',x:m.x,y:m.y,R:m.R*1.3,t:0,d:.35,col:'#ff7aa8'});SFX.boom();G.shake=Math.max(G.shake,3);
  query(m.x,m.y,m.R+30,Q2);for(const e of Q2.slice()){const dx=e.x-m.x,dy=e.y-m.y,d=Math.hypot(dx,dy)||1;if(d<m.R+e.r)hurtEnemy(e,m.dmg,dx/d*260,dy/d*260,true)}
  if(G.wEvo.mine&&!m.child)for(let i=0;i<4;i++){const a=i/4*TAU+rnd(-.3,.3),r=rnd(40,80);G.mines.push(mkMine(m.x+Math.cos(a)*r,m.y+Math.sin(a)*r,true))}
}

/* ---------- SKILLS & ULTS ---------- */
function skillCd(s){return SK[s.k].cd*Math.pow(.85,s.lvl-1)*G.p.cd}
function useSkill(i){
  const s=G&&G.skills[i];if(!s||s.cd>0||state!=='play')return;
  const P=G.p,L=s.lvl;s.cd=skillCd(s);SFX.skill();
  if(s.k==='parse'){for(const g of G.gems)g.m=true;for(const it of G.items)if(it.k==='coin')it.pull=true;G.fx.push({k:'wave',x:P.x,y:P.y,R:600,t:0,d:.6,col:'#4fd1ff'})}
  else if(s.k==='hotfix'){heal(P.maxHp*(.25+.1*(L-1)));SFX.heal();G.fx.push({k:'wave',x:P.x,y:P.y,R:80,t:0,d:.4,col:'#7dffb2'})}
  else if(s.k==='kick'){const R=(220+L*20)*P.area;query(P.x,P.y,R+30,Q);for(const e of Q.slice()){const dx=e.x-P.x,dy=e.y-P.y,d=Math.hypot(dx,dy)||1;if(d<R+e.r){e.kx+=dx/d*700;e.ky+=dy/d*700;e.daze=Math.max(e.daze,2.5+L*.7);hurtEnemy(e,2+L,0,0,true)}}G.fx.push({k:'wave',x:P.x,y:P.y,R,t:0,d:.4,col:'#ffe066'});G.shake=8}
  else if(s.k==='freeze'){const R=(250+L*30)*P.area;query(P.x,P.y,R+30,Q);for(const e of Q){if((e.x-P.x)**2+(e.y-P.y)**2<(R+e.r)**2){const t=(2.2+L*.5)*(e.d.boss?.4:1);e.frozen=Math.max(e.frozen,t);e.stun=Math.max(e.stun,t)}}G.fx.push({k:'wave',x:P.x,y:P.y,R,t:0,d:.5,col:'#a8e6ff'});beep(1800,.3,'sine',.12,-1200)}
  else if(s.k==='dash'){const len=200+L*30;P.dash={vx:P.fx,vy:P.fy,t:.18,spd:len/.18,hit:new Set(),dmg:2+L};P.inv=Math.max(P.inv,.35)}
  buildSkillBar();
}
function fireUlt(){
  if(!G||!G.ult||G.ultC<1||G.ultFx||G.bh||G.od>0||state!=='play')return;
  const P=G.p,amp=G.mega.ultamp||0;G.ultC=0;
  if(G.ult==='purge'){G.ultFx={x:P.x,y:P.y,t:0,R:440*(1+amp*.15),done:false};beep(1200,.7,'sine',.2,-1000)}
  else if(G.ult==='overdrive'){G.od=8*(1+amp*.25);SFX.ult();G.flash=.3;SFX.slow();toastMsg('ОВЕРДРАЙВ','Время замедлено для всех, кроме тебя')}
  else if(G.ult==='blackhole'){let tx=P.x+P.fx*180,ty=P.y+P.fy*180;const tg=pickTarget(P.x,P.y,420,0,null);if(tg){tx=tg.x;ty=tg.y}
    G.bh={x:tx,y:ty,t:0,d:3,R:330*(1+amp*.15),tk:0,kills:0};beep(80,1.5,'sine',.3,-40)}
}
function ultDetonate(f){
  SFX.ult();G.shake=30;G.flash=.7;let kills=0;const amp=G.mega.ultamp||0;
  query(f.x,f.y,f.R+60,Q3);
  for(const e of Q3.slice()){const d=Math.hypot(e.x-f.x,e.y-f.y);if(d>f.R+e.r)continue;
    if(e.isMain){hurtEnemy(e,e.maxHp*(.08+amp*.02),0,0,false,true)}
    else if(e.mini){const full=e.hp>=e.maxHp*.999;e.hp-=e.maxHp*.6;e.flash=.2;if(full)e.hp=Math.max(1,e.hp);if(e.hp<=0)killEnemy(e)}
    else{killEnemy(e);kills++}}
  G.ebul=G.ebul.filter(b=>Math.hypot(b.x-f.x,b.y-f.y)>f.R);
  if(kills>=50)unlock('ult50');toastMsg('/purge','Стёрто '+kills+' ботов');
}
function updateUlt(dt){
  if(G.ult&&!(G.od>0||G.bh||G.ultFx))G.ultC=Math.min(1,G.ultC+dt*(G.ult==='overdrive'?.001:.0018)*(1+(G.mega.ultamp||0)*.3));
  if(G.od>0)G.od-=dt;if(G.dnT)for(const k in G.dnT)if(G.dnT[k]>0)G.dnT[k]-=dt;
  if(G.ultFx){const f=G.ultFx;f.t+=dt;if(!f.done&&f.t>=.8){f.done=true;ultDetonate(f)}if(f.t>1.5)G.ultFx=null}
  if(G.bh){const b=G.bh;b.t+=dt;b.tk-=dt;const amp=G.mega.ultamp||0;
    query(b.x,b.y,b.R+40,Q3);
    for(const bl of G.ebul){const dx=b.x-bl.x,dy=b.y-bl.y,d=Math.hypot(dx,dy)||1;if(d<b.R){bl.vx=bl.vx*.9+dx/d*260*dt*8;bl.vy=bl.vy*.9+dy/d*260*dt*8;if(d<40)bl.t=0}}
    for(const e of Q3){const dx=b.x-e.x,dy=b.y-e.y,d=Math.hypot(dx,dy)||1;if(d>b.R+e.r)continue;e.bhT=.3;const pull=e.d.boss?60:380*(1-d/b.R*.5);e.x+=dx/d*Math.min(d,pull*dt);e.y+=dy/d*Math.min(d,pull*dt)}
    if(b.tk<=0){b.tk=.2;for(const e of Q3.slice()){if(Math.hypot(b.x-e.x,b.y-e.y)>b.R+e.r)continue;if(e.d.boss)hurtEnemy(e,e.maxHp*.004*(1+amp*.3),0,0,true,true);else{const k=e.hp<=e.maxHp*.12;hurtEnemy(e,e.maxHp*.12+1,0,0,true,true);if(k)b.kills++}}}
    if(b.t>=b.d){G.shake=22;G.flash=.4;SFX.ult();query(b.x,b.y,b.R*.6,Q3);for(const e of Q3.slice()){if(e.isMain)hurtEnemy(e,e.maxHp*(.05+amp*.02),0,0,false,true);else if(e.mini){const full=e.hp>=e.maxHp*.999;e.hp-=e.maxHp*.4;if(full)e.hp=Math.max(1,e.hp);if(e.hp<=0)killEnemy(e)}else{killEnemy(e);b.kills++}}
      G.fx.push({k:'boom',x:b.x,y:b.y,R:b.R*.7,t:0,d:.4,col:'#b48cff'});if(b.kills>=50)unlock('ult50');toastMsg('/dev/null','Перемолото '+b.kills+' ботов');G.bh=null}}
}

/* ---------- UPDATE ---------- */
function dyingStep(dt){const D=G.dying,P=G.p;D.t+=dt;
  if(D.t<.7){P.x=D.x+rnd(-1,1)*(2+D.t*6);P.y=D.y+rnd(-1,1)*(2+D.t*6)}
  else if(!D.boom){D.boom=1;P.hidden=1;P.x=D.x;P.y=D.y;G.shake=Math.max(G.shake,22);SFX.boom();for(let i=0;i<26;i++){const a=i/26*TAU+rnd(-.2,.2),v=rnd(120,360);D.sh.push({x:D.x,y:D.y,vx:Math.cos(a)*v,vy:Math.sin(a)*v,r:rnd(3,7),rot:rnd(0,TAU),vr:rnd(-12,12),col:i%3?'#4fd1ff':'#eef1ff'})}G.fx.push({k:'boom',x:D.x,y:D.y,R:90,t:0,d:.4,col:'#4fd1ff'})}
  for(const q of D.sh){q.x+=q.vx*dt;q.y+=q.vy*dt;q.vx*=.96;q.vy*=.96;q.rot+=q.vr*dt}
  G.shake=Math.max(0,G.shake-dt*30);for(const f of G.fx)f.t+=dt;G.fx=G.fx.filter(f=>f.t<f.d);
  if(D.t>=2)gameOver(false)}
function update(dt){
  if(G.dying){dyingStep(dt);return}
  const P=G.p;G.t+=dt;G.bankT=(G.bankT||0)+dt;if(G.bankT>10){G.bankT=0;bankRun()}G.st+=dt;G.noHitT+=dt;
  let mx=(kDown('right')||pad.r?1:0)-(kDown('left')||pad.l?1:0),my=(kDown('down')||pad.d?1:0)-(kDown('up')||pad.u?1:0);
  if(pad.ax*pad.ax+pad.ay*pad.ay>.04){const m=Math.min(1,Math.hypot(pad.ax,pad.ay));mx=pad.ax/Math.hypot(pad.ax,pad.ay)*m;my=pad.ay/Math.hypot(pad.ax,pad.ay)*m}
  if(joy.on){const dx=joy.x-joy.ox,dy=joy.y-joy.oy,d=Math.hypot(dx,dy);if(d>6){const k=Math.min(1,d/50);mx=dx/d*k;my=dy/d*k}}
  if(G.botMove){mx=G.botMove[0];my=G.botMove[1]}
  const ml=Math.hypot(mx,my);if(ml>1){mx/=ml;my/=ml}
  P.spd=P.baseSpd*(G.od>0?1.25:1)*(P.zoneSpd||1);
  P.moving=ml>.1||!!P.dash;
  if(P.moving){P.still=0;P.idle=false}else{P.still+=dt;if(P.still>=1)P.idle=true}
  if(P.dash){const D=P.dash;P.x+=D.vx*D.spd*dt;P.y+=D.vy*D.spd*dt;D.t-=dt;query(P.x,P.y,40,Q);for(const e of Q){if(D.hit.has(e))continue;if((e.x-P.x)**2+(e.y-P.y)**2<(e.r+P.r+10)**2){D.hit.add(e);hurtEnemy(e,D.dmg,D.vx*300,D.vy*300)}}
    if(G.parts.length<[140,300,450][S.set.gfx])G.parts.push({x:P.x,y:P.y,vx:0,vy:0,t:.3,col:'#ffb547',s:5});if(D.t<=0)P.dash=null}
  else{const a=Math.min(1,dt*22);P.vx=(P.vx||0)+(mx*P.spd-(P.vx||0))*a;P.vy=(P.vy||0)+(my*P.spd-(P.vy||0))*a;P.x+=P.vx*dt;P.y+=P.vy*dt}
  P.mv=ml>.1;if(ml>.1){P.fx=mx/ml;P.fy=my/ml;P.moveT+=dt}
  P.hp=Math.min(P.maxHp,P.hp+P.maxHp*(P.regenPct+(P.idle?.01:0))*dt);P.inv-=dt;
  if(P.oh>0)P.oh=Math.max(0,P.oh-P.maxHp*.004*dt);
  if(P.shields<P.shMax){P.shT+=dt*(G.od>0?2:1);if(P.shT>=14*P.cd){P.shT=0;P.shields++}}else P.shT=0;
  const zo=Math.hypot(P.x,P.y)-ARENA,outside=zo>0;$('zoneWarn').hidden=!outside;
  if(outside){const pc=Math.min(80,5*Math.pow(2,zo/90));P.zoneSpd=pc<=10?1+(10-pc)/100:Math.max(.5,1-(pc-10)/140);hurtPlayer(P.maxHp*pc/100*dt,true);
    const zt=Math.round(pc);if(zt!==G.zoneTxt){G.zoneTxt=zt;$('zoneWarn').textContent='ВНЕ ЗОНЫ · −'+zt+'% HP/с'+(P.zoneSpd>1.005?' · скорость +'+Math.round((P.zoneSpd-1)*100)+'%':P.zoneSpd<.995?' · скорость −'+Math.round((1-P.zoneSpd)*100)+'%':'')}}else P.zoneSpd=1;
  if(G.comboT>0){G.comboT-=dt;if(G.comboT<=0){G.combo=0;G.comboMil=100}}
  G.minuteT+=dt;if(G.minuteT>=60){G.minuteT=0;G.stars++}
  for(const s of G.skills)if(s.cd>0)s.cd-=dt*(G.od>0?2:1);
  G.dpsT+=dt;if(G.dpsT>=1){G.dpsBuf.push(G.dpsAcc/G.dpsT);if(G.dpsBuf.length>25)G.dpsBuf.shift();G.dpsAcc=0;G.dpsT=0}
  if(G.stageT>0){G.stageT-=dt;if(G.stageT<=0)levelComplete()}
  director(dt*(G.od>0?.5:1));
  buildGrid();
  weapons(dt);
  updateProjectiles(dt);
  updateUlt(dt);
  const edt=dt*(G.od>0?.5:1);
  // enemies
  for(const e of G.enemies){if(e.dead)continue;
    const dx=P.x-e.x,dy=P.y-e.y,d=Math.hypot(dx,dy)||1,def=e.d;
    if(def.crate){e.flash-=edt;e.pendT-=edt;if(e.pendT<=0){e.pend=0;e.pendN=0}if(d<e.r+P.r&&!P.dash){const ov=e.r+P.r-d;P.x+=dx/d*ov;P.y+=dy/d*ov}continue}
    e.flash-=edt;e.orbCd-=edt;e.ph+=edt;e.pendT-=edt;e.hitT-=edt;if(e.pendT<=0){e.pend=0;e.pendN=0}if(e.slow>0)e.slow-=edt;if(e.daze>0)e.daze-=edt;if(e.frozen>0)e.frozen-=edt;
    const dz=e.daze>0;let vx=0,vy=0;
    if(e.stun>0)e.stun-=edt;
    else if(def.boss)bossAI(e,edt*(dz?.5:1),dx,dy,d);
    else{
      let ux=dx/d,uy=dy/d,sp=e.spd*(e.slow>0?.6:1)*(dz?.5:1);
      if(def.flee){e.life-=edt;if(e.life<=0){e.dead=true;toastMsg('ЗОЛОТОЙ БОТ','Сбежал');continue}if(d<380){ux=-ux;uy=-uy}else{const w=e.ph*.7;ux=Math.cos(w);uy=Math.sin(w);sp*=.35}const cr=Math.hypot(e.x,e.y);if(cr>ARENA-120){ux=ux*.3-e.x/cr;uy=uy*.3-e.y/cr;const l=Math.hypot(ux,uy)||1;ux/=l;uy/=l}}
      else if(def.ranged){
        if(d<(def.rmin||190)){ux=-ux*.7;uy=-uy*.7}else if(d<(def.rmid||270)){ux*=.12;uy*=.12}
        else{query(e.x,e.y,120,Q);for(const o of Q){if(o.d.ranged||o.d.boss||o===e)continue;if(Math.hypot(P.x-o.x,P.y-o.y)<d-20){sp*=.4;break}}}
        e.shootT-=edt*(dz?.5:1);if(e.shootT<=0&&d<(def.rr||420)&&!(e.bhT>0)){const cd=def.cd||[2.6,3.6],bs=def.bs||180,n=def.spread||1;e.shootT=rnd(cd[0],cd[1]);const a=leadAngle(e.x,e.y,{x:P.x,y:P.y,vx:mx*P.spd*.5,vy:my*P.spd*.5},bs);for(let i=0;i<n;i++){const b=a+(i-(n-1)/2)*.2;G.ebul.push({x:e.x,y:e.y,vx:Math.cos(b)*bs,vy:Math.sin(b)*bs,r:def.br||5,t:4,dmg:e.dmg*(dz?.5:1)*(n>1?.7:1)})}}}
      else if(def.healer){
        if(d<240){ux=-ux*.6;uy=-uy*.6}
        e.healT-=edt;if(e.healT<=0){e.healT=3;query(e.x,e.y,130,Q);for(const o of Q){if(o===e||o.d.boss)continue;o.hp=Math.min(o.maxHp,o.hp+o.maxHp*.2)}G.fx.push({k:'wave',x:e.x,y:e.y,R:130,t:0,d:.4,col:'#5ef0e0'})}}
      else if(def.dash){e.dt2=(e.dt2||0)-edt;if(e.ds===1){sp=0;if(e.dt2<=0){e.ds=2;e.dt2=.45;e.da=Math.atan2(dy,dx)}}else if(e.ds===2){ux=Math.cos(e.da);uy=Math.sin(e.da);sp*=4.2;if(e.dt2<=0){e.ds=0;e.dt2=1.3}}else if(d<250&&e.dt2<=0){e.ds=1;e.dt2=.55}}
      else if(def.flank&&d>150){const px=-uy*e.side,py=ux*e.side;ux=ux*.75+px*.6;uy=uy*.75+py*.6;const l=Math.hypot(ux,uy);ux/=l;uy/=l}
      if(def.blink){e.bk=(e.bk??rnd(2,4))-edt;if(e.bk<=0&&d>150){e.bk=rnd(2.6,4);if(G.fx.length<140)G.fx.push({k:'pop',x:e.x,y:e.y,R:e.r*2.4,t:0,d:.3,col:e.col});const k=Math.min(.6,(d-100)/d);e.x+=dx*k;e.y+=dy*k}}
      if(def.bomb){e.bm=(e.bm??rnd(2,4))-edt;if(e.bm<=0){e.bm=rnd(3.5,5);if(G.ebul.length<300)G.ebul.push({x:e.x,y:e.y,vx:0,vy:0,r:9,t:6,dmg:e.dmg*.8,mine:1})}}
      vx=ux*sp;vy=uy*sp;e.x+=vx*edt;e.y+=vy*edt;
    }
    if(!def.boss){e.vx=vx;e.vy=vy}
    e.x+=e.kx*edt;e.y+=e.ky*edt;const kd=Math.pow(.002,edt);e.kx*=kd;e.ky*=kd;
    if(!def.boss){query(e.x,e.y,e.r+14,Q);let c=0;for(const o of Q){if(o===e||c>4)continue;const ox=e.x-o.x,oy=e.y-o.y,rr=e.r+o.r,dd=ox*ox+oy*oy;if(dd<rr*rr&&dd>.01){const dl=Math.sqrt(dd),push=(rr-dl)*.5;e.x+=ox/dl*push;e.y+=oy/dl*push;c++}}}
    if(e.bhT>0)e.bhT-=edt;
    const er=Math.hypot(e.x,e.y);if(er>ARENA&&!def.flee&&!def.crate){e.zT=(e.zT||0)-edt;if(e.zT<=0){e.zT=.5;hurtEnemy(e,e.maxHp*(def.boss?.01:.08)+1,0,0,true,true)}if(e.dead)continue}
    if(er>ARENA+40&&!def.flee){e.x*=(ARENA+40)/er;e.y*=(ARENA+40)/er}
    // contact + body collision (recently-hit mobs are passable for 0.1s)
    const nd=Math.hypot(P.x-e.x,P.y-e.y)||1;
    if(nd<e.r+P.r){
      if(e.dmg>0&&e.frozen<=0&&!(e.bhT>0)){if(def.kami)killEnemy(e);else hurtPlayer(e.dmg*(dz?.5:1),false,e)}
      if(e.hitT<=0&&!P.dash&&!e.dead){const ov=e.r+P.r-nd,ux=(P.x-e.x)/nd,uy=(P.y-e.y)/nd,pw=def.boss?.9:.22;P.x+=ux*ov*pw;P.y+=uy*ov*pw;if(!def.boss){e.x-=ux*ov*(1-pw);e.y-=uy*ov*(1-pw)}}
    }
    if(d>Math.hypot(W,H)*.85+250&&!def.boss&&!def.flee){const[x,y]=spawnPos();e.x=x;e.y=y}
  }
  // bullets
  for(const b of G.bullets){b.x+=b.vx*dt;b.y+=b.vy*dt;b.t-=dt;
    query(b.x,b.y,b.r+40,Q);for(const e of Q){if(b.hit.has(e))continue;if((e.x-b.x)**2+(e.y-b.y)**2<(e.r+b.r)**2){b.hit.add(e);const s=Math.hypot(b.vx,b.vy);hurtEnemy(e,b.dmg,b.vx/s*120,b.vy/s*120);
      if(b.evo){const R=45*G.p.area;G.fx.push({k:'boom',x:b.x,y:b.y,R,t:0,d:.2});query(b.x,b.y,R+30,Q2);for(const o of Q2.slice())if(o!==e&&(o.x-b.x)**2+(o.y-b.y)**2<(R+o.r)**2)hurtEnemy(o,b.dmg*.5,0,0,true)}
      if(--b.pierce<=0){b.t=0;break}}}}
  G.bullets=G.bullets.filter(b=>b.t>0);
  if(G.hook){const h=G.hook;h.t-=edt;if(h.t<=0||h.e.dead||P.dash)G.hook=null;else{const hx=h.e.x-P.x,hy=h.e.y-P.y,hd=Math.hypot(hx,hy)||1;if(hd>h.e.r+40){P.x+=hx/hd*300*edt;P.y+=hy/hd*300*edt}}}
  for(const b of G.ebul){b.x+=b.vx*edt;b.y+=b.vy*edt;b.t-=edt;if(b.arm>0){b.arm-=edt;continue}if((b.x-P.x)**2+(b.y-P.y)**2<(b.r+P.r-3)**2){hurtPlayer(b.dmg);b.t=0}}
  G.ebul=G.ebul.filter(b=>b.t>0);
  // gems
  let streak=0;
  for(const g of G.gems){if(g.got)continue;const dx=P.x-g.x,dy=P.y-g.y,d2=dx*dx+dy*dy;g.age+=dt;
    if(!g.m&&(d2<P.mag*P.mag||(g.age>4&&d2<380*380)))g.m=true;
    if(g.m){const d=Math.sqrt(d2)||1;g.sp=Math.min(1100,g.sp+1600*dt);g.x+=dx/d*g.sp*dt;g.y+=dy/d*g.sp*dt;
      if(d<P.r+8){g.got=true;gainXp(g.v);streak++}}}
  if(streak){G.gemStreak+=streak;SFX.gem(Math.min(40,G.gemStreak))}else if(G.gemStreak)G.gemStreak=Math.max(0,G.gemStreak-dt*20);
  G.gems=G.gems.filter(g=>!g.got);
  for(const it of G.items){if(it.got)continue;const dx=P.x-it.x,dy=P.y-it.y,d=Math.hypot(dx,dy)||1;
    if(it.k==='coin'&&(d<P.mag||it.pull)){const s=it.pull?900:420;it.x+=dx/d*s*dt;it.y+=dy/d*s*dt}
    if(d<P.r+14){it.got=true;
      if(it.k==='coin'){G.stars+=it.v;SFX.coin()}
      else if(it.k==='heart'){const h=P.maxHp*.35;const over=P.hp+h>P.maxHp;heal(h);SFX.heal();toastMsg('ЛЕЧЕНИЕ','+'+Math.round(h)+' HP'+(over?', излишек ушёл в оверхил':''))}
      else if(it.k==='magnet'){for(const g of G.gems)g.m=true;SFX.heal();toastMsg('ПАРСЕР ВСЕГО ЧАТА','Весь опыт летит к тебе')}
      else if(it.k==='cell'){G.ultC=Math.min(1,G.ultC+.5);SFX.heal();toastMsg('ЯЧЕЙКА УЛЬТЫ','+50% заряда')}
      else if(it.k==='chest')openChest(false);
      else if(it.k==='gchest')openChest(true);
      else if(it.k==='ultchest')openUltChoice();
    }}
  G.items=G.items.filter(i=>!i.got);
  if(G.redWave){const rw=G.redWave;rw.r+=1500*dt;for(const e of G.enemies){if(!e.dead&&Math.hypot(e.x-rw.x,e.y-rw.y)<rw.r)killEnemy(e)}
    for(const g of G.gems)g.m=true;if(rw.r>ARENA*2.2)G.redWave=null}
  for(const p of G.parts){p.x+=p.vx*dt;p.y+=p.vy*dt;p.vx*=.92;p.vy*=.92;p.t-=dt}
  G.parts=G.parts.filter(p=>p.t>0);
  for(const t of G.texts){t.y-=40*dt;t.t-=dt}G.texts=G.texts.filter(t=>t.t>0);
  for(const f of G.fx){if(f.delay>0){f.delay-=dt;if(f.delay<=0){f.x=P.x;f.y=P.y}continue}
    if(f.hit&&!f.hitDone){f.hitDone=true;const h=f.hit;query(f.x,f.y,h.R+30,Q);for(const e of Q.slice()){const dx=e.x-f.x,dy=e.y-f.y,d=Math.hypot(dx,dy)||1;if(d<h.R+e.r){hurtEnemy(e,h.dmg,dx/d*h.push,dy/d*h.push,true);if(h.evo)e.stun=1.1}}
      if(h.evo)for(const g of G.gems){if((g.x-f.x)**2+(g.y-f.y)**2<(h.R*2)**2)g.m=true}}
    f.t+=dt}
  G.fx=G.fx.filter(f=>f.t<f.d);
  G.enemies=G.enemies.filter(e=>!e.dead);G.minis=G.minis.filter(e=>!e.dead);
  G.shake*=Math.pow(.004,dt);G.flash=Math.max(0,G.flash-dt);
  if(G.kills>=500)unlock('k500');if(G.kills>=3000)unlock('k3000');if(G.kills>=10000)unlock('k10000');
  if(P.lvl>=40)unlock('lvl40');if(G.maxCombo>=300)unlock('combo300');
  if(Object.keys(P.w).length>=MAX_W)unlock('full');if(G.t>270&&G.noHitT>=90)unlock('nohit');
  if(P.lvl>=15*(G.mut+1))mutate();
  if(G.pending>0&&state==='play')openLevelUp();
}
const P0=()=>G.p;
function bossAI(e,dt,dx,dy,d){
  e.bt-=dt;const main=e.isMain,enr=e.hp<e.maxHp*.5,dz=e.daze>0?.5:1;
  if(e.mode===2){e.x+=e.dvx*dt;e.y+=e.dvy*dt;e.dashT-=dt;if(e.dashT<=0)e.mode=0}
  else if(e.mode===3){e.spiralT-=dt;e.spiralA+=dt*3.2;e.sT=(e.sT||0)-dt;if(e.sT<=0){e.sT=.07;const na=e.arms||3;for(let k=0;k<na;k++){const a=e.spiralA+k*TAU/na;G.ebul.push({x:e.x,y:e.y,vx:Math.cos(a)*190,vy:Math.sin(a)*190,r:6,t:5,dmg:e.dmg*.4*dz})}}if(e.spiralT<=0)e.mode=0}
  else{const sp=e.spd*(e.slow>0?.7:1);e.x+=dx/d*sp*dt;e.y+=dy/d*sp*dt}
  if(e.bt<=0&&e.mode===0){
    const AT=lvd().atk,aa=main?AT:AT.slice(0,3),act=aa[Math.floor(Math.random()*aa.length)],pick={ring:0,dash:1,summon:2,spiral:3}[act]??-1;
    e.bt=(main?(enr?1.5:2.2):(enr?2:2.9));
    if(act==='mines'){const n=main?14:7;for(let i=0;i<n;i++){const a=Math.random()*TAU,r=rnd(60,260);if(G.ebul.length<320)G.ebul.push({x:P0().x+Math.cos(a)*r,y:P0().y+Math.sin(a)*r,vx:0,vy:0,r:10,t:5,dmg:e.dmg*.5*dz,mine:1,arm:.9})}beep(200,.2,'square',.08,-80)}
    else if(act==='snipe'){const n=main?6:3;for(let i=0;i<n;i++){const a=leadAngle(e.x,e.y,{x:P0().x,y:P0().y,vx:0,vy:0},460)+(i-(n-1)/2)*.06;G.ebul.push({x:e.x,y:e.y,vx:Math.cos(a)*460,vy:Math.sin(a)*460,r:5,t:3,dmg:e.dmg*.45*dz})}G.fx.push({k:'warn',x:e.x,y:e.y,a:Math.atan2(dy,dx),t:0,d:.3})}
    else if(act==='hook'){G.hook={x:e.x,y:e.y,t:main?1.1:.7,e};G.fx.push({k:'warn',x:e.x,y:e.y,a:Math.atan2(dy,dx),t:0,d:.4});toastMsg('КРЮК','Тебя тянет к боссу')}
    else if(act==='fan'){const a=Math.atan2(dy,dx),n=main?15:9;for(let i=0;i<n;i++){const b=a+(i-(n-1)/2)*.13;G.ebul.push({x:e.x,y:e.y,vx:Math.cos(b)*230,vy:Math.sin(b)*230,r:6,t:4,dmg:e.dmg*.45*dz})}}
    if(pick===0){const n=(main?26:14)+(enr?8:0),off=Math.random()*TAU;for(let i=0;i<n;i++){const a=off+i/n*TAU;G.ebul.push({x:e.x,y:e.y,vx:Math.cos(a)*170,vy:Math.sin(a)*170,r:6,t:5,dmg:e.dmg*.5*dz})}beep(300,.15,'sawtooth',.1,-150)}
    else if(pick===1){e.mode=2;e.dashT=.7;const a=Math.atan2(dy,dx);e.dvx=Math.cos(a)*e.spd*7;e.dvy=Math.sin(a)*e.spd*7;G.fx.push({k:'warn',x:e.x,y:e.y,a,t:0,d:.35})}
    else if(pick===2){const sm=lvd().summ,n=main?12:6;for(let i=0;i<n;i++){const a=i/n*TAU;spawn(main?sm[i%2]:sm[0],e.x+Math.cos(a)*80,e.y+Math.sin(a)*80)}
      if(main){const a=Math.atan2(dy,dx);for(let i=-3;i<=3;i++){const b=a+i*.12;G.ebul.push({x:e.x,y:e.y,vx:Math.cos(b)*240,vy:Math.sin(b)*240,r:7,t:4,dmg:e.dmg*.5*dz})}}}
    else if(pick===3){e.mode=3;e.spiralT=2.2;e.arms=G.stage===4&&main?6:3}
  }
}
function lvlWave(){const P=G.p,R=170*P.area;G.fx.push({k:'wave',x:P.x,y:P.y,R,t:0,d:.4,col:'#ffe066'});query(P.x,P.y,R+30,Q2);for(const e of Q2.slice()){const dx=e.x-P.x,dy=e.y-P.y,d=Math.hypot(dx,dy)||1;if(d<R+e.r)hurtEnemy(e,2+P.lvl*.15,dx/d*450,dy/d*450,true)}}
function gainXp(v){const P=G.p;P.xp+=v*P.xpMul;while(P.xp>=P.xpNext){P.xp-=P.xpNext;P.lvl++;lvlWave();P.xpNext=Math.floor(4+P.lvl*4+Math.pow(P.lvl,1.56)+Math.pow(Math.max(0,P.lvl-40),2)*.5);G.pending++}}

/* ---------- UPGRADES ---------- */
function candidates(){
  const P=G.p,c=[],owned=Object.keys(P.w).length;
  const LP=lvd().pool;for(const k in WD){if(LP&&!LP.includes(k)&&!P.w[k])continue;const L=P.w[k]||0;if(L>0&&L<5)c.push({kind:'w',k,w:10});else if(!L&&owned<MAX_W)c.push({kind:'w',k,w:owned<3?8:5})}
  for(const k in PD){const L=P.pas[k]||0;if(L<PD[k].max)c.push({kind:'p',k,w:6})}
  for(const k in SK){const s=G.skills.find(x=>x.k===k);if(s){if(s.lvl<3)c.push({kind:'s',k,w:3})}else if(G.skills.length<MAX_SK)c.push({kind:'s',k,w:4})}
  return c;
}
function pickWeighted(pool,n){const out=[];pool=pool.slice();
  while(out.length<n&&pool.length){let s=0;for(const p of pool)s+=p.w;let r=Math.random()*s;for(let i=0;i<pool.length;i++){r-=pool[i].w;if(r<=0){out.push(pool.splice(i,1)[0]);break}}}return out}
function rollChoices(n){const out=pickWeighted(candidates(),n);if(!out.length)return[{kind:'inf',k:'dmg'},{kind:'inf',k:'hp'},{kind:'heal'}];return out}
function applyChoice(c){
  const P=G.p;
  if(c.kind==='w')P.w[c.k]=(P.w[c.k]||0)+1;
  else if(c.kind==='p'){P.pas[c.k]=(P.pas[c.k]||0)+1;if(c.k==='heart')heal(P.maxHp*.2);if(c.k==='shield')P.shields++}
  else if(c.kind==='s'){const s=G.skills.find(x=>x.k===c.k);if(s)s.lvl++;else G.skills.push({k:c.k,lvl:1,cd:0})}
  else if(c.kind==='inf')P.inf[c.k]++;
  else if(c.kind==='heal')heal(P.maxHp*.5);
  else if(c.kind==='fullheal'){P.hp=P.maxHp;P.oh=P.maxHp*.4}
  else if(c.kind==='mega')addMega(c.k);
  else if(c.kind==='evo'){G.wEvo[c.k]=true;unlock('evo')}
  else if(c.kind==='dbl'){for(const k of c.ks)P.w[k]=Math.min(5,P.w[k]+1)}
  else if(c.kind==='ult'){G.ult=c.k;G.ultC=.35+perm('ultc')*.05}
  recalc();buildSkillBar();
}
function choiceCard(c,onPick){
  const P=G.p,b=document.createElement(onPick?'button':'div');b.className='card';if(onPick)b.type='button';
  let ic,nm,lv,ds,col='var(--ink)';
  if(c.kind==='w'){const d=WD[c.k],L=P.w[c.k]||0;ic=d.ic;nm=d.name;col=d.col;
    if(!L){lv='НОВОЕ ОРУЖИЕ · слот '+(Object.keys(P.w).length+1)+'/'+MAX_W;ds=d.desc;b.classList.add('new')}else{lv='ур '+L+' → '+(L+1)+(L+1===5?' · МАКС':'');ds=d.lv[L-1]}}
  else if(c.kind==='p'){const d=PD[c.k],L=P.pas[c.k]||0;ic=d.ic;nm=d.name;lv='пассивка · ур '+L+' → '+(L+1)+' из '+d.max;ds=d.desc}
  else if(c.kind==='s'){const d=SK[c.k],s=G.skills.find(x=>x.k===c.k);ic=d.ic;nm=d.name;col='var(--cyan)';lv=s?'навык · ур '+s.lvl+' → '+(s.lvl+1):'НОВЫЙ НАВЫК · слот '+(G.skills.length+1)+'/'+MAX_SK;ds=s?d.lv:d.desc+'. Перезарядка '+d.cd+' с';b.classList.add('skill')}
  else if(c.kind==='inf'){ic=c.k==='dmg'?'↑':'♥';nm=c.k==='dmg'?'Тонкая настройка':'Доп. память';lv='всё прокачано · ×'+(P.inf[c.k]+1);ds=c.k==='dmg'?'Урон ×1.04':'Макс. HP ×1.05'}
  else if(c.kind==='heal'){ic='♥';nm='Лечение';lv='всё прокачано';ds='Восстановить 50% HP, излишек в оверхил'}
  else if(c.kind==='fullheal'){ic='♥';nm='Полный ребут';lv='СУНДУК';ds='Полное HP и максимальный оверхил';b.classList.add('mega');col='var(--violet)'}
  else if(c.kind==='mega'){const d=MEGA[c.k],L=G.mega[c.k]||0;ic=d.ic;nm=d.name;col='var(--violet)';lv='МЕГА · '+(L?'ур '+L+' → '+(L+1):'новое')+' из '+d.max;ds=d.desc;b.classList.add('mega')}
  else if(c.kind==='evo'){const d=WD[c.k];ic=d.ic;nm=d.evo;col='var(--amber)';lv=d.name+' → ЭВОЛЮЦИЯ';ds=d.evoDesc;b.classList.add('evo')}
  else if(c.kind==='dbl'){ic='⇈';nm='Двойной апгрейд';col='var(--violet)';lv='СУНДУК';ds='+1 ур: '+c.ks.map(k=>WD[k].name).join(' и ');b.classList.add('mega')}
  else if(c.kind==='ult'){const d=ULT[c.k];ic=d.ic;nm=d.name;col='var(--danger)';lv='УЛЬТА';ds=d.desc;b.classList.add('ult')}
  b.innerHTML=`<div class="ic" style="color:${col}">${ic}</div><div class="tx"><span class="lv">${lv}</span><span class="nm">${nm}</span><span class="ds">${ds}</span></div>`;
  if(onPick)b.onclick=onPick;
  return b;
}
let curChoices=null;
function closeModal(){show(null);state='play';last=performance.now()}
function afterPick(){if(G.pending>0)openLevelUp();else closeModal()}
function slotsLine(){const P=G.p;return 'оружие '+Object.keys(P.w).length+'/'+MAX_W+' · навыки '+G.skills.length+'/'+MAX_SK+' · ульта '+(G.ult?ULT[G.ult].name:'нет')}
function openLevelUp(){
  state='levelup';SFX.lvl();
  curChoices=rollChoices(3);renderChoices();
  $('luTitle').textContent='Лвл '+(G.p.lvl-G.pending+1);
  $('luSub').textContent=G.pending>1?'Ещё '+(G.pending-1)+' в очереди':'Выбери улучшение';
  show('lvlup');
}
function renderChoices(){
  const box=$('luCards');box.innerHTML='';$('luSlots').textContent=slotsLine();
  curChoices.forEach(c=>box.appendChild(choiceCard(c,()=>{applyChoice(c);G.pending--;afterPick()})));
  const rb=$('bReroll');rb.hidden=G.p.rerolls<=0;rb.textContent='Перебрать ('+G.p.rerolls+')';
}
$('bReroll').onclick=()=>{if(G.p.rerolls<=0)return;G.p.rerolls--;curChoices=rollChoices(3);renderChoices()};
function openChest(golden){
  const P=G.p;state='levelup';SFX.ach();G.flash=.3;
  const pool=[];
  for(const k of Object.keys(P.w))if(P.w[k]>=5&&!G.wEvo[k])pool.push({kind:'evo',k,w:golden?16:12});
  for(const k in MEGA){if(MEGA[k].needUlt&&!G.ult)continue;if((G.mega[k]||0)<MEGA[k].max)pool.push({kind:'mega',k,w:k==='drone'||k==='collector'?8:5})}
  const low=Object.keys(P.w).filter(k=>P.w[k]<5);if(low.length>=2){const ks=low.sort(()=>Math.random()-.5).slice(0,2);pool.push({kind:'dbl',ks,w:golden?8:5})}
  for(const k in SK){const s=G.skills.find(x=>x.k===k);if(s&&s.lvl<3)pool.push({kind:'s',k,w:3});else if(!s&&G.skills.length<MAX_SK)pool.push({kind:'s',k,w:3})}
  pool.push({kind:'fullheal',w:3});
  let ch=pickWeighted(pool,3);
  $('luTitle').textContent=golden?'Золотой сундук':'Сундук';$('luSub').textContent='Выбери одно мега-улучшение';$('luSlots').textContent=slotsLine();
  const box=$('luCards');box.innerHTML='';
  ch.forEach(c=>box.appendChild(choiceCard(c,()=>{applyChoice(c);afterPick()})));
  $('bReroll').hidden=true;show('lvlup');
}
function openUltChoice(){
  state='levelup';SFX.ach();G.flash=.3;
  $('luTitle').textContent='Ядро ульты';$('luSub').textContent='Выбери ульту на весь забег. Заряжается от убийств, кнопка слева внизу'+(hintOf('ult')?' или '+hintOf('ult'):'')+'.';$('luSlots').textContent='';
  const box=$('luCards');box.innerHTML='';
  Object.keys(ULT).forEach(k=>box.appendChild(choiceCard({kind:'ult',k},()=>{applyChoice({kind:'ult',k});unlock('ult');toastMsg('УЛЬТА ПОЛУЧЕНА',ULT[k].name);afterPick()})));
  $('bReroll').hidden=true;show('lvlup');
}
function hintOf(a){if(padOn())return PB[a]!=null?padName(PB[a]):PB2[a]!=null?padName(PB2[a]):'';if(IS_TOUCH&&!keyUsed)return'';return KB[a]?keyName(KB[a]):KB2[a]?keyName(KB2[a]):''}
function skLabel(i){return hintOf(['sk1','sk2','sk3'][i])}
function updHints(){try{$('hkUlt').textContent=hintOf('ult');$('hkSum').textContent=hintOf('boss');const hp=hintOf('pause');$('hkPause').textContent=hp;$('pauseBtn').classList.toggle('hasK',!!hp);if(G)for(let i=0;i<3;i++){const sm=$('sk'+i).querySelector('small');if(sm)sm.textContent=skLabel(i)}padHelpUpd();helpTxt()}catch(e){}}
function padHelpUpd(){const el=$('padHelp');const on=padOn()&&state!=='play'&&state!=='layout';el.hidden=!on;if(!on)return;const n=i=>padName(i);
  el.innerHTML=state==='levelup'?'<b>'+n(0)+'</b> выбрать · <b>'+n(12)+n(13)+'</b> листать'+($('bReroll').hidden?'':' · <b>'+n(3)+'</b> перебрать'):state==='pause'?'<b>'+n(0)+'</b> выбрать · <b>'+n(1)+'</b> продолжить':'<b>'+n(0)+'</b> выбрать · <b>'+n(1)+'</b> назад · стик/крестовина — навигация'}
function helpTxt(){const el=$('helpCtl');if(!el)return;const L=[];if(IS_TOUCH)L.push('Телефон: тяни пальцем где угодно, кнопки можно переставить в настройках.');
  const kn=a=>[KB[a],KB2[a]].filter(Boolean).map(keyName).join('/');if(HAS_KB)L.push('Клавиатура: движение '+kn('up')+kn('left')+kn('down')+kn('right')+', навыки '+kn('sk1')+' '+kn('sk2')+' '+kn('sk3')+', ульта '+kn('ult')+', босс '+kn('boss')+', пауза '+(kn('pause')||'')+'/Esc, выбор карточки 1–3.');
  if(padSeen||S.set.hadPad){const pn=a=>[PB[a],PB2[a]].filter(x=>x!=null).map(padName).join('/');const mv=[PB.move,PB2.move].filter(x=>x!=null).map(m=>['L3','R3','крестовина'][m]).join(' / ');L.push('Геймпад: движение '+mv+', навыки '+pn('sk1')+' '+pn('sk2')+' '+pn('sk3')+', ульта '+pn('ult')+', босс '+pn('boss')+', пауза '+pn('pause')+'. В меню '+padName(0)+' выбрать, '+padName(1)+' назад.')}
  el.innerHTML=L.join('<br>')}
function buildSkillBar(){
  for(let i=0;i<3;i++){const b=$('sk'+i),s=G&&G.skills[i];if(!s){b.hidden=true;continue}b.hidden=false;b.setAttribute('aria-label',SK[s.k].name);
    b.innerHTML=`<i></i><small>${skLabel(i)}</small><b>${SK[s.k].ic}</b><em></em>`}
  updHints()}
for(let i=0;i<3;i++)tap($('sk'+i),()=>{if(state==='play')useSkill(i)});

/* ---------- ACHIEVEMENTS / TOASTS ---------- */
let toastQ=[],toastBusy=false;
function toastMsg(a,b){toastQ.push([a,b]);if(toastQ.length>4)toastQ.shift();if(!toastBusy)nextToast()}
function nextToast(){const m=toastQ.shift();if(!m){toastBusy=false;return}toastBusy=true;
  const el=document.createElement('div');el.className='toast';el.innerHTML=`<b>${m[0]}</b><span>${m[1]}</span>`;document.body.appendChild(el);
  setTimeout(()=>{el.remove();nextToast()},1500)}
function unlock(id){if(!id||S.ach[id])return;const a=ACH.find(x=>x.id===id);if(!a)return;S.ach[id]=Date.now();S.stars+=a.r;persist();SFX.ach();toastMsg('АЧИВКА · '+a.name,'+'+a.r+' ★ навсегда')}

/* ---------- SCREENS ---------- */
const screens=['menu','shop','achs','lvlup','pause','over','settings','help','binds'];
function show(id){for(const s of screens)$(s).hidden=s!==id;if(id)try{autoFocus()}catch(e){}setTimeout(updHints,0);const inGame=!!G&&(state==='play'||state==='levelup'||state==='pause');for(const b of['hud','pauseBtn','skills'])$(b).hidden=!inGame;$('ultBtn').hidden=!inGame||!G||!G.ult;if(!inGame){$('sumBtn').hidden=true;$('bossbar').hidden=true}}
function startRun(){audioInit();newGame();state='play';S.runs++;persist();show(null);last=performance.now()}
function openPause(){if(state!=='play')return;state='pause';bankRun();
  const box=$('loadout');box.innerHTML='';
  const add=(cls,ic,col,lv,nm)=>{const b=document.createElement('div');b.className='card owned '+cls;b.innerHTML=`<div class="ic" style="color:${col}">${ic}</div><div class="tx"><span class="lv">${lv}</span><span class="nm">${nm}</span></div>`;box.appendChild(b)};
  if(G.ult)add('ult',ULT[G.ult].ic,'var(--danger)','УЛЬТА',ULT[G.ult].name);
  for(const k in G.p.w)add(G.wEvo[k]?'evo':'',WD[k].ic,WD[k].col,'ур '+G.p.w[k]+(G.wEvo[k]?' · ЭВО':''),G.wEvo[k]?WD[k].evo:WD[k].name);
  for(const s of G.skills)add('skill',SK[s.k].ic,'var(--cyan)','навык · ур '+s.lvl,SK[s.k].name);
  for(const k in G.mega)add('mega',MEGA[k].ic,'var(--violet)','МЕГА · ур '+G.mega[k],MEGA[k].name);
  const ps=Object.entries(G.p.pas).map(([k,l])=>PD[k].name+' '+l).join(' · ');if(ps){const p=document.createElement('p');p.className='lead';p.textContent=ps;box.appendChild(p)}
  show('pause')}
function resume(){state='play';show(null);last=performance.now()}
function bankRun(){if(!G||G.over)return;const d=G.stars-(G.banked||0);if(d>0){S.stars+=d;G.banked=G.stars}if(G.t>S.best.time)S.best.time=G.t;if(G.kills>S.best.kills)S.best.kills=G.kills;if(G.stage>S.best.stage)S.best.stage=G.stage;persist()}
function gameOver(win){
  if(G.over)return;if(!win&&!G.dying){const P=G.p;G.dying={t:0,x:P.x,y:P.y,sh:[]};P.hp=0;buzz(1,true);SFX.hurt();return}bankRun();G.over=true;state='over';
  const t=G.t;
  $('ovTitle').innerHTML=win?'УРОВЕНЬ<span>ПРОЙДЕН</span>':'БОТ<span>УПАЛ</span>';
  $('ovSub').textContent=G.stage>1?'Пройдено уровней: '+(G.stage-1)+'. Звёзды сохранены.':(G.st>SUMMON_T?'Босс был доступен. Мобы с каждой минутой злее, иногда лучше призвать раньше.':'Спамеры задавили. Вложи звёзды в апгрейды.');
  if(win)$('ovSub').textContent=G.stage<LVN?'Открыт уровень '+(G.stage+1)+': '+LV[G.stage+1].name+'. Выбери его в меню.':'Все 5 уровней пройдены. Ты победил ботнет.';
  $('oSt').textContent=G.stage;$('oT').textContent=fmt(t);$('oK').textContent=G.kills;$('oL').textContent=G.p.lvl;$('oS').textContent='+'+G.stars;$('oD').textContent=big(G.dealt);
  show('over');
}
function renderLvPick(){const box=$('lvPick');box.innerHTML='';const un=S.unl||1;S.lvSel=Math.min(S.lvSel||1,un);
  for(let i=1;i<=LVN;i++){const b=document.createElement('button');const lock=i>un;b.className='lvb'+(i===S.lvSel?' on':'')+(lock?' lock':'')+(S.clr&&S.clr[i]?' clr':'');b.innerHTML='<b>'+(lock?'🔒':i)+'</b><small>'+(lock?'закрыт':LV[i].name)+'</small>';
    b.onclick=()=>{if(lock){toastMsg('ЗАКРЫТО','Пройди уровень '+(i-1));return}S.lvSel=i;persist();renderLvPick()};box.appendChild(b)}
  const d=$('lvDesc');if(d)d.textContent=LV[S.lvSel].sub}
function renderMenu(){renderLvPick();$('mStars').textContent=S.stars;$('mBest').textContent='Уровень '+(S.lvSel||1)+' · '+LV[S.lvSel||1].name;$('mAch').textContent=Object.keys(S.ach).length+'/'+ACH.length;$('pRuns').textContent=S.runs;$('pKills').textContent=big(S.total);$('pStage').textContent=S.best.stage;$('pTime').textContent=fmt(S.best.time)}
function renderShop(){
  $('sStars').textContent=S.stars;const box=$('shopList');box.innerHTML='';
  for(const p of PERM){const L=perm(p.id),maxed=L>=p.max,cost=permCost(p);
    const c=document.createElement('div');c.className='card';
    c.innerHTML=`<div class="ic" style="color:var(--amber)">${p.ic}</div><div class="tx"><span class="nm">${p.name}</span><span class="ds">${p.desc}</span><div class="pips">${Array.from({length:p.max},(_,i)=>`<i class="${i<L?'on':''}"></i>`).join('')}</div></div>`;
    const b=document.createElement('button');b.className='btn buy';b.textContent=maxed?'макс':cost+' ★';b.disabled=maxed||S.stars<cost;
    b.onclick=()=>{if(S.stars<cost||maxed)return;S.stars-=cost;S.perm[p.id]=L+1;persist();audioInit();SFX.coin();renderShop()};
    c.appendChild(b);box.appendChild(c)}
}
ACH.push({id:'ult',name:'Ядро ульты',desc:'Получить ульту',r:10});
function renderAch(){const box=$('achList');box.innerHTML='';let n=0;
  for(const a of ACH){const on=!!S.ach[a.id];if(on)n++;const d=document.createElement('div');d.className='ach'+(on?'':' lock');d.innerHTML=`<div class="m">${on?'✓':'?'}</div><div><b>${a.name}</b><br><span style="color:var(--muted)">${a.desc}</span></div><div class="r">+${a.r} ★</div>`;box.appendChild(d)}
  $('achCount').textContent=n+'/'+ACH.length}
const toMenu=()=>{state='menu';G=null;renderMenu();show('menu')};
$('bPlay').onclick=startRun;$('bAgain').onclick=startRun;
$('bShop').onclick=()=>{renderShop();show('shop')};$('bOvShop').onclick=()=>{renderShop();show('shop')};
$('bShopBack').onclick=toMenu;$('bAch').onclick=()=>{renderAch();show('achs')};$('bAchBack').onclick=toMenu;$('bOvMenu').onclick=toMenu;
$('bResume').onclick=resume;let quitT=0;$('bQuit').onclick=()=>{const b=$('bQuit');if(Date.now()-quitT<3000){b.classList.remove('warn');b.textContent='Сдаться';quitT=0;gameOver();return}quitT=Date.now();b.classList.add('warn');b.textContent='Точно? Нажми ещё раз';setTimeout(()=>{if(Date.now()-quitT>=2900){b.classList.remove('warn');b.textContent='Сдаться'}},3000)};
function tap(el,fn){el.addEventListener('pointerdown',e=>{if(state!=='play')return;e.preventDefault();e.stopPropagation();fn()});el.addEventListener('click',e=>{if(e.detail===0&&state==='play')fn()})}
tap($('pauseBtn'),openPause);tap($('ultBtn'),fireUlt);tap($('sumBtn'),summonBoss);
let setBack='menu';
function renderSettings(){$('sMusic').value=Math.round(S.set.music*100);$('sSfx').value=Math.round(S.set.sfx*100);$('sBs').value=Math.round(S.set.bs*100);
  const t=(id,on,a,b)=>{const el=$(id);el.classList.toggle('on',on);el.textContent=on?a:b};t('tShake',S.set.shake,'вкл','выкл');t('tNums',S.set.nums,'вкл','выкл');t('tMap',true,S.set.mapLeft?'слева':'справа','');$('sVib').value=Math.round(vibS()*100);devVis();t('tGfx',S.set.gfx>0,['низкое','среднее','высокое'][S.set.gfx],'низкое');t('tRes',true,['экономное','среднее','чёткое','авто'][S.set.res??3],'');t('tCap',S.set.cap>0,S.set.cap?S.set.cap+'':'нет','нет')}
function openSettings(from){setBack=from;renderSettings();show('settings')}
function devVis(){const hp=IS_TOUCH,pd=padSeen||S.set.hadPad;const row=id=>$(id).closest('.srow')||$(id);
  row('sBs').hidden=!hp;$('bLayout').hidden=!hp;$('bLayoutReset').hidden=!hp;row('sVib').hidden=!(hp||pd);
  $('bBinds').hidden=false;$('btKb').hidden=!HAS_KB;void pd;$('btPad').hidden=false;if(!HAS_KB)bindTab='pad';
  $('bBinds').textContent=HAS_KB?'Управление (клавиши, геймпад)':'Управление геймпадом'}
$('bSet').onclick=()=>openSettings('menu');$('bSet2').onclick=()=>openSettings('pause');
$('bSetBack').onclick=()=>{persist();if(setBack==='pause'){state='pause';show('pause')}else toMenu()};
$('sMusic').oninput=e=>{S.set.music=e.target.value/100;audioInit();applyVol()};
$('sSfx').oninput=e=>{S.set.sfx=e.target.value/100;audioInit();applyVol();SFX.coin()};
$('sBs').oninput=e=>{S.set.bs=e.target.value/100;applyLayout()};
$('tShake').onclick=()=>{S.set.shake=!S.set.shake;renderSettings()};$('tNums').onclick=()=>{S.set.nums=!S.set.nums;renderSettings()};$('tMap').onclick=()=>{S.set.mapLeft=!S.set.mapLeft;renderSettings()};$('sVib').oninput=e=>{S.set.vibS=e.target.value/100;S.set.vib=undefined;persist()};$('sVib').onchange=()=>buzz(.15);
$('tGfx').onclick=()=>{S.set.gfx=(S.set.gfx+2)%3;renderSettings()};$('tRes').onclick=()=>{S.set.res=((S.set.res??3)+3)%4;resize();renderSettings()};$('tCap').onclick=()=>{S.set.cap=S.set.cap===0?60:S.set.cap===60?30:0;renderSettings()};
$('bHelp').onclick=()=>show('help');
let bindTab='kb';
function renderBinds(){const L=$('bindList');if(!L||$('binds').hidden)return;L.innerHTML='';$('btKb').classList.toggle('on',bindTab==='kb');$('btPad').classList.toggle('on',bindTab==='pad');
  try{devVis()}catch(e){}$('bVibTest').hidden=bindTab!=='pad';$('bindHint').textContent=bindTab==='kb'?'Каждому действию можно дать две клавиши. Нажми на ячейку, затем клавишу (Esc — отмена). × убирает доп. клавишу.':(pad.idx>=0?'Геймпад: '+(pad.type==='ps'?'PlayStation':'Xbox')+'. Нажми на ячейку, затем кнопку на геймпаде. Для движения нажми ячейку и двинь нужный стик или крестовину.':'Подключи геймпад и нажми любую кнопку.');
  const LIST=bindTab==='pad'?[['move','Движение'],...ACTS.slice(4)]:ACTS;
  const hd=document.createElement('div');hd.className='srow bhd';hd.innerHTML='<label></label><span>основная</span><span>доп.</span>';L.appendChild(hd);
  const kb=bindTab==='kb';
  for(const[a,nm]of LIST){const row=document.createElement('div');row.className='srow brow';row.innerHTML='<label>'+nm+'</label>';
    for(const slot of[0,1]){const M=kb?[KB,KB2][slot]:[PB,PB2][slot],v=M[a],w=rebind&&rebind.a===a&&rebind.kind===bindTab&&rebind.slot===slot;
      const cell=document.createElement('span');cell.className='bcell';const b=document.createElement('button');b.className='tog bk'+(w?' wait':'')+(v==null?' empty':'');
      b.textContent=w?'жду…':a==='move'?(v==null?'—':MOVES[v].replace(/ \(.*\)/,'').replace('Левый стик','L3').replace('Правый стик','R3')):kb?keyName(v):padName(v);
      b.onclick=()=>{rebind={kind:bindTab,a,slot};renderBinds()};cell.appendChild(b);
      if(slot===1&&v!=null&&!w){const x=document.createElement('button');x.className='tog bx';x.textContent='×';x.setAttribute('aria-label','Очистить');x.onclick=()=>{if(a==='move'){PB2.move=null;S.set.pad2={...PB2};persist()}else setBind(bindTab,a,1,null);renderBinds()};cell.appendChild(x)}
      row.appendChild(cell)}
    L.appendChild(row)}}
$('bBinds').onclick=()=>{devVis();show('binds');renderBinds()};$('btKb').onclick=()=>{bindTab='kb';rebind=null;renderBinds()};$('btPad').onclick=()=>{bindTab='pad';rebind=null;renderBinds()};
$('bVibTest').onclick=()=>{if(pad.idx<0){$('bindHint').textContent='Геймпад не подключён: нажми любую кнопку на нём';return}padRumble(500,vibS()||1,t=>{$('bindHint').textContent='Вибрация: '+t+(!vibS()?'. В настройках сила вибрации 0 — при уроне не будет':'')})};
$('bBindDef').onclick=()=>{if(bindTab==='kb'){KB={...KB_DEF};KB2={...KB2_DEF};S.set.kb=S.set.kb2=null}else{PB={...PB_DEF};PB2={...PB2_DEF};S.set.pad=S.set.pad2=null}persist();renderBinds();updHints()};
$('bBindBack').onclick=()=>{rebind=null;show('settings');if(G)buildSkillBar()};$('bHelpBack').onclick=toMenu;
/* button layout editor: drag any action button, positions saved as % of screen */
const LAY=['ultBtn','sk0','sk1','sk2','sumBtn','pauseBtn'];
function applyLayout(){document.documentElement.style.setProperty('--bs',S.set.bs);
  if(S.set.layout.skills){const L=S.set.layout.skills;for(let i=0;i<3;i++)S.set.layout['sk'+i]={x:L.x+i*62*S.set.bs/innerWidth*100,y:L.y};delete S.set.layout.skills}
  for(const id of LAY){const el=$(id),L=S.set.layout[id];if(L){const w=(el.offsetWidth||60)/innerWidth*100,h=(el.offsetHeight||60)/innerHeight*100;const x=Math.max(0,Math.min(100-w,L.x)),y=Math.max(0,Math.min(100-h,L.y));el.style.left=x+'%';el.style.top=y+'%';el.style.right='auto';el.style.bottom='auto';el.style.transform='none'}else{el.style.left=el.style.top=el.style.right=el.style.bottom=el.style.transform=''}}}
addEventListener('resize',()=>{try{applyLayout()}catch(e){}});
let layPrev=null,drag=null;
function openLayout(){layPrev=state;state='layout';for(const sc of screens)$(sc).hidden=true;document.body.classList.add('layout');$('layoutBar').hidden=false;$('hud').hidden=true;
  $('ultBtn').hidden=false;$('ulttxt').innerHTML='УЛЬТА';$('sumBtn').hidden=false;$('sumBtn').disabled=false;$('sumTxt').textContent='☠ Босс';$('pauseBtn').hidden=false;
  $('skills').hidden=false;for(let i=0;i<3;i++){const b=$('sk'+i);b.hidden=false;b.innerHTML='<i></i><small>'+(i+1)+'</small><b>✦</b><em></em>'}}
function closeLayout(){document.body.classList.remove('layout');$('layoutBar').hidden=true;persist();state=layPrev;
  for(const id of LAY)$(id).hidden=true;if(G)buildSkillBar();else for(let i=0;i<3;i++)$('sk'+i).hidden=true;openSettings(setBack)}
for(const id of LAY){$(id).addEventListener('pointerdown',e=>{if(state!=='layout')return;e.preventDefault();e.stopPropagation();const el=$(id),r=el.getBoundingClientRect();drag={id,el,dx:e.clientX-r.left,dy:e.clientY-r.top};try{el.setPointerCapture(e.pointerId)}catch(_){}},true)}
addEventListener('pointermove',e=>{if(!drag)return;const x=Math.max(0,Math.min(innerWidth-drag.el.offsetWidth,e.clientX-drag.dx)),y=Math.max(0,Math.min(innerHeight-drag.el.offsetHeight,e.clientY-drag.dy));
  S.set.layout[drag.id]={x:x/innerWidth*100,y:y/innerHeight*100};applyLayout()});
addEventListener('pointerup',()=>{drag=null});
$('bLayout').onclick=openLayout;$('bLayoutDone').onclick=closeLayout;$('bLayoutDef').onclick=()=>{S.set.layout={};applyLayout()};
$('bLayoutReset').onclick=()=>{S.set.layout={};applyLayout();persist();toastMsg('ГОТОВО','Кнопки на стандартных местах')};
applyLayout();
addEventListener('pointerdown',()=>audioInit(),{once:true});

document.addEventListener('visibilitychange',()=>{if(document.hidden){if(state==='play')openPause();else bankRun()}else if(AC&&AC.state!=='running'){try{AC.resume()}catch(e){}}});
addEventListener('pointerdown',()=>{if(AC&&AC.state!=='running'){try{AC.resume()}catch(e){}}},{capture:true,passive:true});
addEventListener('pagehide',()=>bankRun());addEventListener('beforeunload',()=>bankRun());

/* ---------- RENDER ---------- */
let hudT=0;
const circ=(x,y,r)=>{ctx.beginPath();ctx.arc(x,y,Math.max(.5,r),0,TAU)};
let FBG=null;function floorBG(){if(FBG)return FBG;const R=ARENA+400,sc=.1,c=document.createElement('canvas');c.width=c.height=Math.round(R*2*sc);const x=c.getContext('2d');x.fillStyle='#0e1428';x.fillRect(0,0,c.width,c.height);x.scale(sc,sc);x.translate(R,R);
  const fg=x.createRadialGradient(0,0,0,0,0,ARENA);const pl=G?lvd().fl:LV[1].fl;fg.addColorStop(0,pl[0]);fg.addColorStop(.6,pl[1]);fg.addColorStop(1,pl[2]);x.fillStyle=fg;x.beginPath();x.arc(0,0,ARENA,0,TAU);x.fill();
  x.fillStyle='rgba(255,40,70,.13)';x.beginPath();x.rect(-R,-R,R*2,R*2);x.arc(0,0,ARENA,0,TAU,true);x.fill('evenodd');c.R=R;FBG=c;return c}
function render(dt){
  ctx.setTransform(DPR,0,0,DPR,0,0);
  let camX,camY;
  if(G){camX=G.p.x-W/2;camY=G.p.y-H/2;if(G.shake>.3&&S.set.shake){camX+=rnd(-G.shake,G.shake);camY+=rnd(-G.shake,G.shake)}}
  else{const t=performance.now()/1000;camX=t*30;camY=t*12}
  {const RB=ARENA+400;if(!G||camX<-RB||camY<-RB||camX+W>RB||camY+H>RB){ctx.fillStyle=G?'rgba(60,14,34,1)':'#0e1428';ctx.fillRect(0,0,W,H)}}
  const gs=48,ox=-((camX%gs)+gs)%gs,oy=-((camY%gs)+gs)%gs;
  if(!G){ctx.fillStyle='#1d2750';for(let x=ox;x<W;x+=gs)for(let y=oy;y<H;y+=gs)ctx.fillRect(x-1.5,y-1.5,3,3);drawAttract();return}
  ctx.save();ctx.translate(-camX,-camY);
  {const B=floorBG();if(S.set.gfx>=1){const k=B.width/(B.R*2),x1=Math.max(-B.R,camX-4),y1=Math.max(-B.R,camY-4),x2=Math.min(B.R,camX+W+4),y2=Math.min(B.R,camY+H+4);if(x2>x1&&y2>y1)ctx.drawImage(B,(x1+B.R)*k,(y1+B.R)*k,(x2-x1)*k,(y2-y1)*k,x1,y1,x2-x1,y2-y1)}else{ctx.fillStyle=Math.hypot(G.p.x,G.p.y)>ARENA-W?'#1a1430':'#0e1428';ctx.fillRect(camX,camY,W,H)}
   const g2=96,x0=Math.floor(camX/g2)*g2,y0=Math.floor(camY/g2)*g2;ctx.strokeStyle='rgba(80,110,220,.07)';ctx.lineWidth=1;ctx.beginPath();
   for(let x=x0;x<camX+W+g2;x+=g2){ctx.moveTo(x,camY);ctx.lineTo(x,camY+H)}for(let y=y0;y<camY+H+g2;y+=g2){ctx.moveTo(camX,y);ctx.lineTo(camX+W,y)}ctx.stroke();
   ctx.fillStyle='rgba(110,140,255,.16)';for(let x=x0;x<camX+W+g2;x+=g2)for(let y=y0;y<camY+H+g2;y+=g2)ctx.fillRect(x-1.5,y-1.5,3,3);
   const t0=performance.now()/1000;
   if(S.set.gfx>=1)for(const d of DECOR){if(d.x<camX-60||d.x>camX+W+60||d.y<camY-60||d.y>camY+H+60)continue;ctx.save();ctx.translate(d.x,d.y);ctx.rotate(d.rot);const s2=d.s;
     if(d.k===0){ctx.strokeStyle='rgba(90,130,255,.14)';ctx.lineWidth=2;ctx.strokeRect(-s2,-s2,s2*2,s2*2);ctx.fillStyle='rgba(90,130,255,.06)';ctx.fillRect(-s2,-s2,s2*2,s2*2);ctx.fillStyle='rgba(140,170,255,.25)';for(let i=-1;i<=1;i++){ctx.fillRect(-s2-6,i*s2*.5-1.5,6,3);ctx.fillRect(s2,i*s2*.5-1.5,6,3)}}
     else if(d.k===1){ctx.strokeStyle='rgba(94,240,224,.12)';ctx.lineWidth=2;ctx.beginPath();ctx.moveTo(-s2*2,0);ctx.lineTo(0,0);ctx.lineTo(s2*.8,s2*.8);ctx.lineTo(s2*2.2,s2*.8);ctx.stroke();ctx.fillStyle='rgba(94,240,224,'+(.15+.15*Math.sin(t0*2+d.h*9))+')';circ(s2*2.2,s2*.8,3.5);ctx.fill();circ(-s2*2,0,3);ctx.fill()}
     else if(d.k===2){ctx.strokeStyle='rgba(180,140,255,.12)';ctx.lineWidth=1.5;circ(0,0,s2);ctx.stroke();ctx.beginPath();ctx.arc(0,0,s2*.6,t0*.5+d.h*6,t0*.5+d.h*6+2);ctx.stroke()}
     else{ctx.fillStyle='rgba(255,120,160,.07)';ctx.beginPath();for(let i=0;i<6;i++){const a=i/6*6.2832;ctx.lineTo(Math.cos(a)*s2,Math.sin(a)*s2)}ctx.closePath();ctx.fill();ctx.strokeStyle='rgba(255,120,160,.12)';ctx.stroke()}
     ctx.restore()}}
  const P=G.p,vis=(x,y,m)=>x>camX-m&&x<camX+W+m&&y>camY-m&&y<camY+H+m;
  const tt=performance.now()/1000;
  ctx.strokeStyle='rgba(255,77,109,'+(.5+Math.sin(tt*3)*.2)+')';ctx.lineWidth=4;ctx.setLineDash([18,12]);ctx.lineDashOffset=-tt*30;{const ccx=camX+W/2,ccy=camY+H/2,cd=Math.hypot(ccx,ccy),hr=Math.hypot(W,H)/2;if(cd>ARENA-hr){const ca=Math.atan2(ccy,ccx),sp=Math.min(Math.PI,hr/ARENA*1.6+.05);ctx.beginPath();ctx.arc(0,0,ARENA,ca-sp,ca+sp);ctx.stroke()}}ctx.setLineDash([]);
  // patches
  for(const p of G.patches){if(!vis(p.x,p.y,p.R))continue;const k=1-p.t/p.life;ctx.fillStyle=p.evo?'rgba(255,90,40,'+(.28*k)+')':'rgba(255,138,61,'+(.22*k)+')';circ(p.x,p.y,p.R*(.8+.2*Math.sin(tt*10+p.x)));ctx.fill()}
  if(G.auraR){ctx.fillStyle=G.wEvo.aura?'rgba(255,181,71,.07)':'rgba(94,240,224,.07)';ctx.strokeStyle=G.wEvo.aura?'rgba(255,181,71,.35)':'rgba(94,240,224,.3)';ctx.lineWidth=1.5;circ(P.x,P.y,G.auraR*(1+Math.sin(tt*5)*.02));ctx.fill();ctx.stroke()}
  // black hole
  if(G.bh){const b=G.bh;const g=ctx.createRadialGradient(b.x,b.y,0,b.x,b.y,b.R);g.addColorStop(0,'rgba(0,0,0,.95)');g.addColorStop(.25,'rgba(60,20,110,.6)');g.addColorStop(1,'rgba(180,140,255,0)');ctx.fillStyle=g;circ(b.x,b.y,b.R);ctx.fill();
    ctx.strokeStyle='rgba(180,140,255,.5)';ctx.lineWidth=2;for(let i=0;i<3;i++){ctx.beginPath();ctx.arc(b.x,b.y,b.R*(.3+.25*i),tt*3+i,tt*3+i+2);ctx.stroke()}}
  for(const m of G.mines){if(!vis(m.x,m.y,20))continue;const armed=m.arm<=0;ctx.fillStyle=armed?(Math.sin(m.ph)>0?'#ff7aa8':'#c4466e'):'#5a3346';
    ctx.beginPath();for(let i=0;i<10;i++){const a=i/10*TAU+m.ph*.2,r=i%2?5:(m.child?8:10);ctx.lineTo(m.x+Math.cos(a)*r,m.y+Math.sin(a)*r)}ctx.closePath();ctx.fill()}
  if(S.set.gfx>=2){ctx.save();ctx.globalCompositeOperation='lighter';for(const g of G.gems){if(!vis(g.x,g.y,10)||g.v<6)continue;ctx.fillStyle=g.v>=30?'rgba(255,77,109,.18)':'rgba(125,255,178,.12)';circ(g.x,g.y,g.v>=30?16:11);ctx.fill()}ctx.restore()}
  for(const g of G.gems){if(!vis(g.x,g.y,10))continue;const s=g.v>=30?7:g.v>=6?5.5:4;ctx.fillStyle=g.v>=30?'#ff4d6d':g.v>=6?'#7dffb2':'#4fd1ff';
    ctx.beginPath();ctx.moveTo(g.x,g.y-s);ctx.lineTo(g.x+s*.75,g.y);ctx.lineTo(g.x,g.y+s);ctx.lineTo(g.x-s*.75,g.y);ctx.closePath();ctx.fill()}
  ctx.textAlign='center';ctx.textBaseline='middle';
  for(const it of G.items){if(!vis(it.x,it.y,30))continue;const bob=Math.sin(tt*4+it.x)*2;
    if(it.k==='coin')star(it.x,it.y+bob,7,'#ffd700');
    else if(it.k==='heart')heart(it.x,it.y+bob,10);
    else if(it.k==='magnet'){ctx.strokeStyle='#4fd1ff';ctx.lineWidth=3;ctx.beginPath();ctx.arc(it.x,it.y+bob,8,Math.PI,0,true);ctx.stroke()}
    else if(it.k==='cell'){ctx.fillStyle='#ffb547';circ(it.x,it.y+bob,9);ctx.fill();ctx.fillStyle='#1a1200';ctx.font='bold 11px monospace';ctx.fillText('☢',it.x,it.y+bob)}
    else if(it.k==='chest'||it.k==='gchest'){const gold=it.k==='gchest';ctx.save();ctx.translate(it.x,it.y+bob);ctx.fillStyle=gold?'rgba(255,215,0,.2)':'rgba(255,181,71,.18)';circ(0,0,gold?30:24);ctx.fill();ctx.fillStyle=gold?'#ffd700':'#ffb547';rr(-15,-11,30,22,4);ctx.fill();ctx.shadowBlur=0;ctx.fillStyle='#7a4a00';ctx.fillRect(-15,-2,30,3);if(gold){ctx.fillStyle='#fff';ctx.fillRect(-3,-5,6,8)}ctx.restore()}
    else if(it.k==='ultchest'){ctx.save();ctx.translate(it.x,it.y+bob);ctx.rotate(tt*2);ctx.fillStyle='rgba(255,77,109,.2)';circ(0,0,28);ctx.fill();ctx.fillStyle='#ff4d6d';ctx.beginPath();for(let i=0;i<6;i++){const a=i/6*TAU;ctx.lineTo(Math.cos(a)*16,Math.sin(a)*16)}ctx.closePath();ctx.fill();ctx.shadowBlur=0;ctx.fillStyle='#fff';circ(0,0,5);ctx.fill();ctx.restore()}
  }
  for(const f of G.fx){if(f.delay>0)continue;const k=f.t/f.d;
    if(f.R&&!vis(f.x,f.y,f.R+10))continue;
    if(f.k==='wave'){ctx.strokeStyle=f.col;ctx.globalAlpha=Math.max(0,1-k);ctx.lineWidth=6*(1-k)+1;circ(f.x,f.y,f.R*(.2+.8*k));ctx.stroke();ctx.globalAlpha=1}
    else if(f.k==='spk'){const k=f.t/f.d;ctx.strokeStyle='rgba(255,107,107,'+(1-k)+')';ctx.lineWidth=3;ctx.beginPath();for(let i=0;i<12;i++){const a=i/12*TAU,r1=G.p.r+4+k*10,r2=r1+8;ctx.moveTo(f.x+Math.cos(a)*r1,f.y+Math.sin(a)*r1);ctx.lineTo(f.x+Math.cos(a)*r2,f.y+Math.sin(a)*r2)}ctx.stroke()}
    else if(f.k==='boom'){ctx.save();ctx.globalCompositeOperation='lighter';ctx.fillStyle=f.col||'#ffb547';ctx.globalAlpha=Math.max(0,(1-k)*.5);circ(f.x,f.y,f.R*(.4+.6*k));ctx.fill();ctx.globalAlpha=Math.max(0,(1-k)*.6);ctx.fillStyle='#fff';circ(f.x,f.y,f.R*.3*(1-k));ctx.fill();ctx.restore();ctx.globalAlpha=1}
    else if(f.k==='pop'){if(S.set.gfx<1||!vis(f.x,f.y,f.R))continue;ctx.strokeStyle=f.col;ctx.globalAlpha=Math.max(0,1-k)*.8;ctx.lineWidth=3*(1-k)+.5;circ(f.x,f.y,f.R*(.3+.7*k));ctx.stroke();ctx.globalAlpha=1}
    else if(f.k==='warn'){ctx.strokeStyle='#ff4d6d';ctx.globalAlpha=Math.max(0,1-k);ctx.lineWidth=14;ctx.beginPath();ctx.moveTo(f.x,f.y);ctx.lineTo(f.x+Math.cos(f.a)*400,f.y+Math.sin(f.a)*400);ctx.stroke();ctx.globalAlpha=1}
  }
  if(G.laserN){const len=G.laserLen,ev=G.wEvo.laser;for(let b=0;b<G.laserN;b++){const a=G.laserA+b/G.laserN*TAU;const ex2=P.x+Math.cos(a)*len,ey2=P.y+Math.sin(a)*len;ctx.save();if(S.set.gfx>=1)ctx.globalCompositeOperation='lighter';ctx.lineCap='round';ctx.strokeStyle=ev?'rgba(255,181,71,.18)':'rgba(255,107,139,.18)';ctx.lineWidth=22+Math.sin(tt*30+b)*4;ctx.beginPath();ctx.moveTo(P.x,P.y);ctx.lineTo(ex2,ey2);ctx.stroke();ctx.strokeStyle=ev?'rgba(255,200,110,.55)':'rgba(255,120,150,.55)';ctx.lineWidth=8;ctx.stroke();ctx.strokeStyle='#fff0f4';ctx.lineWidth=2.5;ctx.stroke();ctx.fillStyle=ev?'#ffb547':'#ff8aa5';circ(ex2,ey2,5+Math.sin(tt*25)*1.5);ctx.fill();ctx.restore()}}
  for(const k of G.strikes){if(!vis(k.x,k.y,k.R))continue;const f=Math.min(1,k.t/.6);ctx.strokeStyle='rgba(199,166,255,'+(.4+.6*f)+')';ctx.lineWidth=2;circ(k.x,k.y,k.R*(1.6-f*.6));ctx.stroke();ctx.beginPath();ctx.moveTo(k.x-k.R*.4,k.y);ctx.lineTo(k.x+k.R*.4,k.y);ctx.moveTo(k.x,k.y-k.R*.4);ctx.lineTo(k.x,k.y+k.R*.4);ctx.stroke()}
  for(const tu of G.turrets){if(!vis(tu.x,tu.y,20))continue;ctx.save();ctx.translate(tu.x,tu.y);ctx.globalAlpha=tu.life<2?.5+.5*Math.sin(tt*20):1;ctx.fillStyle='#2d4a1e';rr(-10,-10,20,20,4);ctx.fill();ctx.rotate(tu.a);ctx.fillStyle='#9be15d';ctx.fillRect(0,-3,14,6);circ(0,0,5);ctx.fill();ctx.restore()}
  if(S.set.gfx>=1){ctx.fillStyle='rgba(0,0,10,.3)';ctx.beginPath();for(const e of G.enemies){if(!vis(e.x,e.y,e.r+14))continue;ctx.moveTo(e.x+e.r,e.y+e.r*.8);ctx.ellipse(e.x,e.y+e.r*.8,e.r,e.r*.35,0,0,TAU)}ctx.moveTo(P.x+P.r,P.y+P.r*.9);ctx.ellipse(P.x,P.y+P.r*.9,P.r,P.r*.35,0,0,TAU);ctx.fill()}
  for(const e of G.enemies){if(!vis(e.x,e.y,e.r+14))continue;
    if(e.d.boss){drawBoss(e,tt);continue}
    if(e.d.crate){ctx.save();ctx.translate(e.x,e.y);const r=e.r;ctx.fillStyle=e.flash>0?'#fff':'#2a3766';rr(-r,-r,r*2,r*2,4);ctx.fill();ctx.strokeStyle='#8fa6e8';ctx.lineWidth=2;rr(-r,-r,r*2,r*2,4);ctx.stroke();ctx.beginPath();ctx.moveTo(-r+3,-r+3);ctx.lineTo(r-3,r-3);ctx.moveTo(r-3,-r+3);ctx.lineTo(-r+3,r-3);ctx.strokeStyle='rgba(143,166,232,.5)';ctx.stroke();ctx.fillStyle='#ffd27a';ctx.fillRect(-3,-r,6,r*2);
      if(e.hp<e.maxHp){ctx.fillStyle='#ffffff22';ctx.fillRect(-r,r+4,r*2,3);ctx.fillStyle='#ffd27a';ctx.fillRect(-r,r+4,r*2*Math.max(0,e.hp/e.maxHp),3)}ctx.restore();continue}
    if(e.elite&&S.set.gfx>=2){ctx.save();ctx.globalCompositeOperation='lighter';const gg=ctx.createRadialGradient(e.x,e.y,e.r*.5,e.x,e.y,e.r*2.2);gg.addColorStop(0,'rgba(255,200,60,.35)');gg.addColorStop(1,'rgba(255,200,60,0)');ctx.fillStyle=gg;circ(e.x,e.y,e.r*2.2);ctx.fill();ctx.restore()}
    const wob=1+Math.sin(e.ph*6)*.05;
    if(e.type==='gold'){ctx.fillStyle='rgba(255,215,0,.22)';circ(e.x,e.y,e.r*1.9);ctx.fill()}
    {const sp=sprite(e.flash>0?'#ffffff':(e.type==='kami'&&Math.sin(e.ph*14)>0)?'#ffd0a8':e.col,e.g,e.r,e.mut),hs=sp.h*wob;ctx.drawImage(sp,e.x-hs,e.y-hs,hs*2,hs*2)}
    if(e.elite){ctx.strokeStyle='#ffd700';ctx.lineWidth=2.5;circ(e.x,e.y,e.r+4);ctx.stroke();ctx.fillStyle='#ffd700';ctx.beginPath();const cy=e.y-e.r-8;ctx.moveTo(e.x-8,cy+5);ctx.lineTo(e.x-8,cy-2);ctx.lineTo(e.x-4,cy+2);ctx.lineTo(e.x,cy-5);ctx.lineTo(e.x+4,cy+2);ctx.lineTo(e.x+8,cy-2);ctx.lineTo(e.x+8,cy+5);ctx.closePath();ctx.fill()}
    if(e.frozen>0){ctx.fillStyle='rgba(168,230,255,.55)';circ(e.x,e.y,e.r+2);ctx.fill()}
    if(e.daze>0){ctx.fillStyle='#ffe066';for(let i=0;i<3;i++){const a=tt*4+i*2.1;circ(e.x+Math.cos(a)*e.r,e.y-e.r-4+Math.sin(a)*3,2);ctx.fill()}}
    if(e.slow>0){ctx.strokeStyle='#ffb54788';ctx.lineWidth=1.5;circ(e.x,e.y,e.r+3);ctx.stroke()}
    if((e.type==='chan'||e.type==='healer')&&e.hp<e.maxHp){ctx.fillStyle='#ffffff22';ctx.fillRect(e.x-e.r,e.y+e.r+4,e.r*2,3);ctx.fillStyle=e.col;ctx.fillRect(e.x-e.r,e.y+e.r+4,e.r*2*Math.max(0,e.hp/e.maxHp),3)}
  }
  if(S.set.gfx>=2){ctx.save();ctx.globalCompositeOperation='lighter';for(const b of G.bullets){if(!vis(b.x,b.y,10))continue;ctx.fillStyle=b.evo?'rgba(255,181,71,.18)':'rgba(120,190,255,.16)';circ(b.x,b.y,b.r*2.6);ctx.fill()}ctx.restore()}
  for(const b of G.bullets){if(!vis(b.x,b.y,10))continue;ctx.fillStyle=b.evo?'#ffb547':b.col;ctx.save();ctx.translate(b.x,b.y);ctx.rotate(Math.atan2(b.vy,b.vx));if(b.rail)ctx.fillRect(-b.r*6,-b.r*.4,b.r*12,b.r*.8);else ctx.fillRect(-b.r*1.8,-b.r*.6,b.r*3.6,b.r*1.2);ctx.restore()}
  for(const b of G.boomers){if(!vis(b.x,b.y,20))continue;ctx.save();ctx.translate(b.x,b.y);ctx.rotate(b.spin);ctx.strokeStyle=G.wEvo.boomer?'#ffb547':'#ffd27a';ctx.lineWidth=4;ctx.lineCap='round';ctx.beginPath();ctx.moveTo(-b.r,0);ctx.lineTo(0,0);ctx.lineTo(0,-b.r);ctx.stroke();ctx.restore()}
  for(const m of G.missiles){if(!vis(m.x,m.y,12))continue;ctx.save();ctx.translate(m.x,m.y);ctx.rotate(m.a);ctx.fillStyle='#ff9f43';ctx.beginPath();ctx.moveTo(9,0);ctx.lineTo(-6,-4);ctx.lineTo(-6,4);ctx.closePath();ctx.fill();ctx.restore()}
  if(S.set.gfx>=1){ctx.save();ctx.globalCompositeOperation='lighter';ctx.fillStyle='rgba(255,60,90,.22)';for(const b of G.ebul){if(!vis(b.x,b.y,14))continue;circ(b.x,b.y,b.r*2.2);ctx.fill()}ctx.restore()}
  for(const b of G.ebul)if(b.mine&&vis(b.x,b.y,20)){ctx.strokeStyle=b.arm>0?'#ff4d6d55':'#ff4d6d';ctx.lineWidth=2;circ(b.x,b.y,b.r+3+Math.sin(tt*10)*2);ctx.stroke()}
  ctx.fillStyle='#ff4d6d';for(const b of G.ebul){if(!vis(b.x,b.y,10))continue;circ(b.x,b.y,b.r);ctx.fill()}
  ctx.fillStyle='#ffd0d8';for(const b of G.ebul){if(!vis(b.x,b.y,10))continue;circ(b.x,b.y,b.r*.4);ctx.fill()}
  if(G.orbs)for(const[x,y]of G.orbs){if(!vis(x,y,12))continue;ctx.fillStyle=G.wEvo.orbit?'#ffb547':'#b48cff';ctx.save();ctx.translate(x,y);ctx.rotate(tt*8);rr(-8,-8,16,16,4);ctx.fill();ctx.fillStyle='#0b1022';ctx.fillRect(-3,-3,6,6);ctx.restore()}
  for(const c of G.collectors){if(!vis(c.x,c.y,60))continue;ctx.save();ctx.translate(c.x,c.y);ctx.strokeStyle='rgba(125,255,178,.15)';ctx.lineWidth=1;circ(0,0,55);ctx.stroke();ctx.rotate(c.a||0);ctx.fillStyle='#7dffb2';rr(-10,-7,20,14,4);ctx.fill();ctx.fillStyle='#0b1022';ctx.fillRect(2,-3,5,6);
    ctx.restore()}
  for(const d of G.drones){if(!vis(d.x,d.y,12))continue;ctx.save();ctx.translate(d.x,d.y);ctx.rotate(tt*3);ctx.fillStyle='#4fd1ff';ctx.beginPath();ctx.moveTo(0,-9);ctx.lineTo(8,6);ctx.lineTo(-8,6);ctx.closePath();ctx.fill();ctx.restore()}
  drawPlayer(P,tt);
  for(const f of G.fx)if(f.k==='zap'){ctx.strokeStyle='#ffe066';ctx.globalAlpha=Math.max(0,1-f.t/f.d);ctx.lineWidth=3;ctx.beginPath();
    for(let i=0;i<f.pts.length;i++){const[x,y]=f.pts[i];if(!i)ctx.moveTo(x,y);else{const[px,py]=f.pts[i-1];for(let s=1;s<4;s++){const k=s/4;ctx.lineTo(px+(x-px)*k+rnd(-8,8),py+(y-py)*k+rnd(-8,8))}ctx.lineTo(x,y)}}ctx.stroke();ctx.globalAlpha=1}
  ctx.save();if(S.set.gfx>=2)ctx.globalCompositeOperation='lighter';for(const p of G.parts){if(!vis(p.x,p.y,8))continue;ctx.globalAlpha=Math.min(1,p.t*3);ctx.fillStyle=p.col;ctx.fillRect(p.x-p.s/2,p.y-p.s/2,p.s,p.s)}ctx.restore();ctx.globalAlpha=1;
  for(const t of G.texts){if(!vis(t.x,t.y,30))continue;ctx.globalAlpha=Math.min(1,t.t*2.5);ctx.fillStyle=t.col||(t.crit?'#ffb547':'#ffffff');ctx.font=(t.crit?'800 15px ':'700 11px ')+'"JetBrains Mono",monospace';ctx.fillText(t.v,t.x,t.y)}ctx.globalAlpha=1;
  if(G.ultFx){const f=G.ultFx;if(!f.done){const k=f.t/.8;ctx.strokeStyle='rgba(255,181,71,.8)';ctx.lineWidth=3;ctx.setLineDash([10,8]);circ(f.x,f.y,f.R);ctx.stroke();ctx.setLineDash([]);
      ctx.fillStyle='rgba(255,181,71,'+(.08+k*.15)+')';circ(f.x,f.y,f.R*k);ctx.fill();ctx.fillStyle='#ffb547';circ(f.x,f.y-(1-k)*600,12);ctx.fill()}
    else{const k=(f.t-.8)/.7;ctx.fillStyle='rgba(255,220,150,'+Math.max(0,1-k)*.6+')';circ(f.x,f.y,f.R*(.8+k*.3));ctx.fill()}}
  if(G.redWave){const rw=G.redWave;ctx.strokeStyle='rgba(255,40,70,.9)';ctx.lineWidth=40;circ(rw.x,rw.y,rw.r);ctx.stroke();ctx.fillStyle='rgba(255,40,70,.08)';circ(rw.x,rw.y,rw.r);ctx.fill()}
  ctx.restore();
  const marks=[];const outZ=Math.hypot(P.x,P.y)>ARENA;
  if(outZ){const d0=Math.hypot(P.x,P.y);marks.push([P.x-P.x/d0*(d0-ARENA+300),P.y-P.y/d0*(d0-ARENA+300),'#7dffb2',18])}
  else for(const it of G.items){if(it.k==='chest'||it.k==='gchest')marks.push([it.x,it.y,it.k==='gchest'?'#ffd700':'#ffb547',14]);else if(it.k==='heart')marks.push([it.x,it.y,'#ff4d6d',10]);else if(it.k==='ultchest')marks.push([it.x,it.y,'#ff4d6d',16])}
  if(!outZ)for(const e of G.enemies)if(e.d.boss||e.type==='gold')marks.push([e.x,e.y,e.isMain?'#ff4d6d':e.mini?'#b48cff':'#ffd700',e.isMain?16:13]);
  const drawn=[];marks.sort((u,v)=>(v[3]-u[3])||(Math.hypot(u[0]-P.x,u[1]-P.y)-Math.hypot(v[0]-P.x,v[1]-P.y)));
  for(const[x,y,col,s]of marks){if(vis(x,y,-10))continue;const cx0=P.x-camX,cy0=P.y-camY,a=Math.atan2(y-P.y,x-P.x),k=Math.max(95,Math.min(170,Math.min(W,H)*.3));
    const px=cx0+Math.cos(a)*k,py=cy0+Math.sin(a)*k;const near=drawn.find(o=>Math.hypot(o.x-px,o.y-py)<30);if(near){near.n++;continue}const rec={x:px,y:py,a,col,n:0};drawn.push(rec);ctx.save();ctx.translate(px,py);ctx.rotate(a);ctx.fillStyle=col;ctx.beginPath();ctx.moveTo(s,0);ctx.lineTo(-s*.6,-s*.7);ctx.lineTo(-s*.6,s*.7);ctx.closePath();ctx.fill();ctx.restore();
    const dist=Math.round(Math.hypot(x-P.x,y-P.y)/10);ctx.fillStyle=col;ctx.font='700 10px "JetBrains Mono",monospace';ctx.textAlign='center';ctx.fillText(dist+'м',px-Math.cos(a)*22,py-Math.sin(a)*22)}
  for(const o of drawn)if(o.n){ctx.font='800 10px "JetBrains Mono",monospace';ctx.fillStyle='#0b1022';circ(o.x-Math.cos(o.a)*22+14,o.y-Math.sin(o.a)*22-12,8);ctx.fill();ctx.fillStyle=o.col;ctx.textAlign='center';ctx.fillText('+'+o.n,o.x-Math.cos(o.a)*22+14,o.y-Math.sin(o.a)*22-11)}
  if(joy.on&&state==='play'){ctx.strokeStyle='#ffffff30';ctx.lineWidth=2;circ(joy.ox,joy.oy,50);ctx.stroke();
    const dx=joy.x-joy.ox,dy=joy.y-joy.oy,d=Math.hypot(dx,dy),k=d>50?50/d:1;ctx.fillStyle='#ffffff40';circ(joy.ox+dx*k,joy.oy+dy*k,20);ctx.fill()}
  drawMinimap(P,tt);
  const lowHp=P.hp/P.maxHp,outside=Math.hypot(P.x,P.y)>ARENA;
  if(lowHp<.35||P.inv>.3||outside){const a=outside?.45+Math.sin(tt*8)*.1:lowHp<.35?(.35-lowHp)*1.4+Math.sin(tt*6)*.05:.22;const g=ctx.createRadialGradient(W/2,H/2,Math.min(W,H)*.3,W/2,H/2,Math.max(W,H)*.7);g.addColorStop(0,'rgba(255,40,70,0)');g.addColorStop(1,'rgba(255,40,70,'+Math.max(0,a)+')');ctx.fillStyle=g;ctx.fillRect(0,0,W,H)}
  if(G.od>0){ctx.fillStyle='rgba(60,90,200,.12)';ctx.fillRect(0,0,W,H);const g=ctx.createRadialGradient(W/2,H/2,Math.min(W,H)*.3,W/2,H/2,Math.max(W,H)*.7);g.addColorStop(0,'rgba(255,181,71,0)');g.addColorStop(1,'rgba(255,181,71,.28)');ctx.fillStyle=g;ctx.fillRect(0,0,W,H)}
  if(G.flash>0){ctx.fillStyle='rgba(255,255,255,'+G.flash*.6+')';ctx.fillRect(0,0,W,H)}
  hudT-=dt;if(hudT<=0){hudT=.08;updateHud(P)}
}
let MMC=null,mmT=0;
function drawMinimap(P,tt){
  const hud=$('hud'),top=hud.offsetTop+50,R=Math.min(58,W*.14),cx=S.set.mapLeft?R+16:W-R-16,cy=top+R+12,sz=Math.ceil((R+6)*2),now=performance.now();
  if(!MMC||MMC.sz!==sz||MMC.dpr!==DPR||MMC.cx!==cx||MMC.cy!==cy||now-mmT>120){mmT=now;if(!MMC||MMC.sz!==sz||MMC.dpr!==DPR){MMC=document.createElement('canvas');MMC.width=MMC.height=Math.ceil(sz*DPR);MMC.sz=sz;MMC.dpr=DPR}
    MMC.cx=cx;MMC.cy=cy;const main=ctx;ctx=MMC.getContext('2d');ctx.setTransform(DPR,0,0,DPR,0,0);ctx.clearRect(0,0,sz,sz);ctx.translate(-(cx-sz/2),-(cy-sz/2));
    try{drawMinimapRaw(P,tt)}finally{ctx=main}}
  ctx.drawImage(MMC,cx-sz/2,cy-sz/2,sz,sz);
}
function drawMinimapRaw(P,tt){
  const hud=$('hud');const top=hud.offsetTop+50;
  const R=Math.min(58,W*.14),cx=S.set.mapLeft?R+16:W-R-16,cy=top+R+12,sc=R/ARENA;
  ctx.save();ctx.fillStyle='rgba(8,12,28,.78)';circ(cx,cy,R+4);ctx.fill();
  ctx.strokeStyle='rgba(255,77,109,.7)';ctx.lineWidth=1.5;circ(cx,cy,R);ctx.stroke();
  circ(cx,cy,R+4);ctx.clip();
  ctx.strokeStyle='rgba(255,255,255,.2)';ctx.lineWidth=1;ctx.strokeRect(cx+(P.x-W/2)*sc,cy+(P.y-H/2)*sc,W*sc,H*sc);
  ctx.fillStyle='rgba(126,166,255,.55)';let n=0;for(const e of G.enemies){if(e.d.boss||e.type==='gold')continue;if(e.d.crate){ctx.fillStyle='rgba(200,200,220,.8)';ctx.fillRect(cx+e.x*sc-1.5,cy+e.y*sc-1.5,3,3);ctx.fillStyle='rgba(126,166,255,.55)';continue}if(n++>260)break;ctx.fillRect(cx+e.x*sc-.75,cy+e.y*sc-.75,1.5,1.5)}
  for(const c of G.collectors){ctx.fillStyle='#7dffb2';ctx.fillRect(cx+c.x*sc-1.5,cy+c.y*sc-1.5,3,3)}
  for(const it of G.items){const x=cx+it.x*sc,y=cy+it.y*sc;
    if(it.k==='heart')heart(x,y,4.5);
    else if(it.k==='chest'||it.k==='gchest'){ctx.fillStyle=it.k==='gchest'?'#ffd700':'#ffb547';ctx.fillRect(x-3.5,y-2.5,7,5)}
    else if(it.k==='ultchest'){ctx.fillStyle='#ff4d6d';circ(x,y,4);ctx.fill()}
    else if(it.k==='cell'||it.k==='magnet'){ctx.fillStyle='#4fd1ff';ctx.fillRect(x-1.5,y-1.5,3,3)}}
  const blink=Math.sin(tt*8)>0;
  for(const e of G.enemies){if(!(e.d.boss||e.type==='gold'))continue;const x=cx+e.x*sc,y=cy+e.y*sc;ctx.fillStyle=e.isMain?'#ff4d6d':e.mini?'#b48cff':'#ffd700';circ(x,y,e.isMain?5:e.mini?4:3);ctx.fill();if(e.isMain&&blink){ctx.strokeStyle='#ff4d6d';circ(x,y,8);ctx.stroke()}}
  ctx.fillStyle='#ffb547';circ(cx+P.x*sc,cy+P.y*sc,3.2);ctx.fill();ctx.strokeStyle='#fff';ctx.lineWidth=1;ctx.stroke();
  ctx.restore();
}
function updateHud(P){
  $('xpfill').style.width=(P.xp/P.xpNext*100).toFixed(1)+'%';$('hpfill').style.width=Math.max(0,P.hp/P.maxHp*100)+'%';
  $('ohfill').style.width=Math.min(100,P.oh/P.maxHp*250)+'%';
  $('hptxt').textContent=Math.max(0,Math.ceil(P.hp))+' / '+P.maxHp+(P.oh>=1?'  +'+Math.round(P.oh):'');
  $('shtxt').textContent=P.shMax?'⬡'.repeat(P.shields)+'⬢'.repeat(Math.max(0,P.shMax-P.shields)).replace(/⬢/g,'·'):'';
  const reg=P.maxHp*(P.regenPct+(P.idle?.01:0));$('regtxt').textContent=reg>0?'+'+reg.toFixed(1)+'/с':'';
  $('timer').textContent=fmt(G.st);$('stageChip').textContent='Уровень '+G.stage;$('lvl').textContent=P.lvl;$('kills').textContent=G.kills;$('stars').textContent=G.stars;
  $('mutChip').hidden=!G.mut;$('mutChip').textContent='мутация '+G.mut+' · след. на '+(15*(G.mut+1))+' лвл';$('idleChip').hidden=!P.idle;{const c=G.ct,el=$('ctChip');el.hidden=!c;if(c)el.textContent='контракт: '+c.txt+(c.k==='nohit'?'':' · '+c.prog+'/'+c.need)+' · '+Math.ceil(c.t)+'с'}
  $('odChip').hidden=!(G.od>0);if(G.od>0)$('odChip').textContent='ОВЕРДРАЙВ '+G.od.toFixed(1)+'с';
  const cb=$('combo');if(G.combo>=15){cb.style.opacity=1;cb.innerHTML='×'+G.combo+'<small>комбо · награда на ×'+G.comboMil+'</small>'}else cb.style.opacity=0;
  const tb=G.main||G.minis[0];const bb=$('bossbar');
  if(tb){bb.hidden=false;bb.className=G.main?'':'mini';$('bossname').textContent=tb.name+(G.minis.length>1&&!G.main?' ×'+G.minis.length:'');$('bossfill').style.width=Math.max(0,tb.hp/tb.maxHp*100)+'%'}else bb.hidden=true;
  const ub=$('ultBtn');ub.hidden=false;ub.classList.toggle('none',!G.ult);if(!G.ult)$('ulttxt').innerHTML='нет<br>ульты';
  if(G.ult){const busy=G.ultFx||G.bh||G.od>0,ready=G.ultC>=1&&!busy;ub.classList.toggle('ready',ready);$('ultfill').style.height=(G.ultC*100)+'%';$('ulttxt').innerHTML=ULT[G.ult].name+'<br>'+(busy?'…':ready?'ГОТОВ':Math.floor(G.ultC*100)+'%')}
  G.skills.forEach((s,i)=>{const b=$('sk'+i);if(!b)return;const cd=skillCd(s),k=Math.max(0,s.cd)/cd;b.firstChild.style.height=(k*100)+'%';b.classList.toggle('ready',s.cd<=0);b.lastChild.textContent=s.cd>0?Math.ceil(s.cd):''});
  const sb=$('sumBtn');
  if(G.main||G.redWave||G.stageT>0){sb.hidden=true}else{sb.hidden=false;const left=SUMMON_T-G.st;sb.disabled=left>0;$('sumTxt').textContent=left>0?'Босс через '+fmt(left):'☠ Призвать босса'}
}
function rr(x,y,w,h,r){ctx.beginPath();ctx.moveTo(x+r,y);ctx.arcTo(x+w,y,x+w,y+h,r);ctx.arcTo(x+w,y+h,x,y+h,r);ctx.arcTo(x,y+h,x,y,r);ctx.arcTo(x,y,x+w,y,r);ctx.closePath()}
const SPR=new Map();try{document.fonts&&document.fonts.ready.then(()=>SPR.clear())}catch(e){}
function sprite(col,g,r,mu){r=Math.max(4,Math.round(r));mu=Math.min(3,mu|0);const k=col+g+r+'|'+mu;let c=SPR.get(k);if(c)return c;
  const h=Math.ceil(Math.max(r*1.3,r+4+mu*3)+2),sc=2;c=document.createElement('canvas');c.width=c.height=h*2*sc;const x=c.getContext('2d');x.scale(sc,sc);x.translate(h,h);
  x.fillStyle=col;x.beginPath();x.arc(0,0,r,0,TAU);x.moveTo(-r*.55,r*.75);x.lineTo(-r*.95,r*1.15);x.lineTo(-r*.15,r*.95);x.closePath();x.fill();
  if(g){x.fillStyle='#0b1022';x.font='700 '+Math.round(r*1.05)+'px "JetBrains Mono",monospace';x.textAlign='center';x.textBaseline='middle';x.fillText(g,0,1)}
  if(mu){x.strokeStyle='#ff8a3d';x.lineWidth=1.5;for(let i=0;i<mu;i++){x.beginPath();x.arc(0,0,r+3+i*3,0,TAU);x.stroke()}}
  c.h=h;if(SPR.size>400)SPR.clear();SPR.set(k,c);return c}
function bubble(x,y,r){r=Math.max(1,r);ctx.beginPath();ctx.arc(x,y,r,0,TAU);ctx.moveTo(x-r*.55,y+r*.75);ctx.lineTo(x-r*.95,y+r*1.15);ctx.lineTo(x-r*.15,y+r*.95);ctx.closePath()}
function star(x,y,r,col){ctx.fillStyle=col;ctx.beginPath();for(let i=0;i<10;i++){const a=i/10*TAU-Math.PI/2,rad=i%2?r*.45:r;ctx.lineTo(x+Math.cos(a)*rad,y+Math.sin(a)*rad)}ctx.closePath();ctx.fill()}
function heart(x,y,s){ctx.fillStyle='#ff4d6d';ctx.beginPath();ctx.moveTo(x,y+s*.9);ctx.bezierCurveTo(x-s*1.4,y-s*.1,x-s*.6,y-s*1.1,x,y-s*.35);ctx.bezierCurveTo(x+s*.6,y-s*1.1,x+s*1.4,y-s*.1,x,y+s*.9);ctx.fill()}
function drawPlayer(P,tt){if(G.dying){const D=G.dying;for(const q of D.sh){ctx.save();ctx.translate(q.x,q.y);ctx.rotate(q.rot);ctx.globalAlpha=Math.max(0,1-(D.t-.7)/1.3);ctx.fillStyle=q.col;ctx.fillRect(-q.r,-q.r*.6,q.r*2,q.r*1.2);ctx.restore()}if(P.hidden)return;if(Math.floor(D.t*20)%2){ctx.save();ctx.globalAlpha=.85;ctx.fillStyle='#fff';circ(P.x,P.y,P.r+2);ctx.fill();ctx.restore();return}}
  if(P.inv>0&&!P.dash&&Math.floor(tt*20)%2)ctx.globalAlpha=.4;
  ctx.save();ctx.translate(P.x,P.y);
  ctx.strokeStyle='#4fd1ff14';ctx.lineWidth=1;circ(0,0,P.mag);ctx.stroke();
  if(P.idle){ctx.strokeStyle='rgba(125,255,178,'+(.4+.2*Math.sin(tt*4))+')';ctx.lineWidth=2;ctx.setLineDash([4,6]);circ(0,0,30);ctx.stroke();ctx.setLineDash([])}
  if(G.od>0){ctx.strokeStyle='rgba(255,181,71,.8)';ctx.lineWidth=3;circ(0,0,24+Math.sin(tt*20)*2);ctx.stroke()}
  if(P.shields>0){ctx.strokeStyle='rgba(79,209,255,.75)';ctx.lineWidth=2;ctx.beginPath();for(let i=0;i<6;i++){const a=i/6*TAU+tt*.5;ctx.lineTo(Math.cos(a)*26,Math.sin(a)*26)}ctx.closePath();ctx.stroke();if(P.shields>1){ctx.font='700 9px monospace';ctx.fillStyle='#4fd1ff';ctx.fillText('×'+P.shields,22,-22)}}
  if(P.oh>0){ctx.strokeStyle='rgba(79,209,255,.5)';ctx.lineWidth=2;ctx.beginPath();ctx.arc(0,0,21,0,TAU*Math.min(1,P.oh/(P.maxHp*.4)));ctx.stroke()}
  const bob=Math.sin(P.moveT*14)*1.5;
  ctx.fillStyle=G.od>0?'#ffd27a':'#ffb547';rr(-15,-14+bob,30,26,9);ctx.fill();
  ctx.fillRect(-1.5,-21+bob,3,7);circ(0,-22+bob,3.5);ctx.fill();
  ctx.fillStyle='#0b1022';rr(-11,-9+bob,22,14,6);ctx.fill();
  const ex=P.mv?P.fx*2.5:0,ey=P.mv?P.fy*2:0;ctx.fillStyle=P.idle?'#7dffb2':'#4fd1ff';
  if(P.idle){ctx.fillRect(-8+ex,-2+bob+ey,6,2);ctx.fillRect(2+ex,-2+bob+ey,6,2)}
  else{ctx.beginPath();ctx.arc(-5+ex,-2+bob+ey,2.6,0,TAU);ctx.arc(5+ex,-2+bob+ey,2.6,0,TAU);ctx.fill()}
  ctx.restore();ctx.globalAlpha=1;
}
function drawBoss(e,t){
  ctx.save();ctx.translate(e.x,e.y);
  ctx.rotate(t*(e.mode===2?6:e.mode===3?3:1));ctx.fillStyle=e.isMain?lvd().bcol:'#b48cff';
  const sp=e.isMain?14:10;for(let i=0;i<sp;i++){ctx.rotate(TAU/sp);ctx.beginPath();ctx.moveTo(e.r-4,-7);ctx.lineTo(e.r+(e.isMain?18:12),0);ctx.lineTo(e.r-4,7);ctx.fill()}
  ctx.restore();
  const base=e.isMain?(e.hp<e.maxHp*.5?'#ffffff99':lvd().bcol):(e.hp<e.maxHp*.5?'#7d55c9':'#b48cff');
  if(e.isMain){ctx.fillStyle='rgba(255,77,109,.15)';circ(e.x,e.y,e.r*1.5);ctx.fill()}
  ctx.fillStyle=e.flash>0?'#fff':base;bubble(e.x,e.y,e.r);ctx.fill();ctx.shadowBlur=0;
  if(e.frozen>0){ctx.fillStyle='rgba(168,230,255,.45)';circ(e.x,e.y,e.r+2);ctx.fill()}
  ctx.fillStyle='#0b1022';ctx.font='800 '+Math.round(e.r)+'px system-ui';ctx.fillText('☠',e.x,e.y+2);
  ctx.fillStyle='#ffffff22';ctx.fillRect(e.x-e.r,e.y+e.r+10,e.r*2,4);ctx.fillStyle=base;ctx.fillRect(e.x-e.r,e.y+e.r+10,e.r*2*Math.max(0,e.hp/e.maxHp),4);
}
const attract=Array.from({length:22},()=>({x:Math.random(),y:Math.random()*.75,t:['spam','scam','chan','shoot','ref','kami','healer','gold'][(Math.random()*8)|0],s:rnd(.2,.6),off:0}));
const AT={shotT:0,zaps:[],parts:[]};
function drawAttract(){const t=performance.now()/1000;ctx.textAlign='center';ctx.textBaseline='middle';
  const bx=W/2,by=H*.9+Math.sin(t*2)*4,pos=a=>[((a.x*W+a.off+t*a.s*60)%(W+60)+W+60)%(W+60)-30,a.y*H+Math.sin(t*a.s*3+a.x*9)*12];
  for(const a of attract){const d=ET[a.t],[x,y]=pos(a);ctx.globalAlpha=.4;ctx.fillStyle=d.col;bubble(x,y,d.r*1.3);ctx.fill();ctx.fillStyle='#0b1022';ctx.font='700 '+Math.round(d.r*1.3)+'px monospace';ctx.fillText(d.g,x,y+1)}
  if(t-AT.shotT>.7){AT.shotT=t;const vis=attract.filter(a=>{const[x]=pos(a);return x>20&&x<W-20});const a=vis[(Math.random()*vis.length)|0];
    if(a){const[x,y]=pos(a);AT.zaps.push({x,y,t:0});for(let i=0;i<10;i++){const g=Math.random()*TAU,s=rnd(40,140);AT.parts.push({x,y,vx:Math.cos(g)*s,vy:Math.sin(g)*s,t:.6,col:ET[a.t].col})}a.off-=W*rnd(.6,.9)}}
  ctx.globalAlpha=1;for(const z of AT.zaps){z.t+=1/60;ctx.strokeStyle='rgba(79,209,255,'+Math.max(0,1-z.t*4)+')';ctx.lineWidth=3;ctx.beginPath();ctx.moveTo(bx,by-20);ctx.lineTo(z.x,z.y);ctx.stroke()}AT.zaps=AT.zaps.filter(z=>z.t<.25);
  for(const p of AT.parts){p.t-=1/60;p.x+=p.vx/60;p.y+=p.vy/60;ctx.globalAlpha=Math.max(0,p.t*1.6);ctx.fillStyle=p.col;ctx.fillRect(p.x-2,p.y-2,4,4)}AT.parts=AT.parts.filter(p=>p.t>0);
  ctx.globalAlpha=.9;ctx.fillStyle='#ffb547';rr(bx-15,by-14,30,26,9);ctx.fill();ctx.fillRect(bx-1.5,by-21,3,7);circ(bx,by-22,3.5);ctx.fill();ctx.fillStyle='#0b1022';rr(bx-11,by-9,22,14,6);ctx.fill();
  ctx.fillStyle='#4fd1ff';circ(bx-5,by-3,2.6);ctx.fill();circ(bx+5,by-3,2.6);ctx.fill();ctx.globalAlpha=1}

/* ---------- LOOP ---------- */
let last=performance.now();
let fpsN=0,fpsT=0,fpsV=0;
function frame(now){try{pollPad()}catch(e){}if(S.set.cap&&now-last<1000/S.set.cap-2){requestAnimationFrame(frame);return}const rawFt=now-last;const dt=Math.max(0,Math.min(.1,rawFt/1000));last=now;
  if(S.set.res===3&&state==='play'&&rawFt>0&&rawFt<1000){ftN++;dynT+=rawFt;const tgt=S.set.cap?1000/S.set.cap:16.7;
    if(dynT>1000&&ftN>=4){ftEma=dynT/ftN;dynT=0;ftN=0;const mx=Math.min(2,window.devicePixelRatio||1);
      if(ftEma>tgt*1.3&&dynDPR>.6){dynDPR=Math.max(.6,ftEma>tgt*2.5?dynDPR*.7:dynDPR-.2);resize()}else if(ftEma<tgt*1.08&&dynDPR<mx){dynDPR=Math.min(mx,dynDPR+.15);resize()}}}
  try{if(state==='play'&&G){if(dt>.05){update(dt/2);if(state==='play')update(dt/2)}else update(dt)}render(Math.min(dt,.05));
  }catch(err){console.error(err)}
  requestAnimationFrame(frame)}
renderMenu();show('menu');requestAnimationFrame(frame);
window.__dbg={mus:()=>MUS.tr+":"+MUS.loop,xp:v=>gainXp(v),hurt:(d)=>hurtPlayer(d),openSettings:f=>openSettings(f),pb:()=>PB,setTab:t=>{bindTab=t;renderBinds()},get dyn(){return [dynDPR,ftEma,dynT,DPR,S.set.res]},render:()=>render(1/60),keys,pick:i=>{const c=curChoices[i||0];if(c){applyChoice(c);G.pending--;afterPick()}},spawn:(...a)=>spawn(...a),get G(){return G},start:startRun,get state(){return state},update:dt=>update(dt),summon:summonBoss,ult:fireUlt,skill:useSkill,chest:openChest,bar:()=>buildSkillBar()};
})();
