{
const SUITS=['♠','♥','♣','♦'],RANKS=['9','10','J','Q','K','A'];
const SN={'♠':'Spades','♥':'Hearts','♣':'Clubs','♦':'Diamonds'};
const RV={'9':1,'10':2,'J':3,'Q':4,'K':5,'A':6};
const NAMES=['You','West','Partner','East'];
const ALL=[];for(const s of SUITS)for(const r of RANKS)ALL.push({s,r,id:r+s});
const TH=0.3,NPLAY=300,NBID=300;
// Easy loses through its card play, not its bidding (David, Dec 28, after #71): it bids like Hard (the same simulations,
// no wobble in the cutoff, by the game score near the end) but plays from 25 simulations with 30% deliberate weaker plays.
const LVL={easy:{n:25,err:.3,bn:NBID,noise:0},medium:{n:100,err:.08,bn:120,noise:.2},hard:{n:NPLAY,err:0,bn:NBID,noise:0}};
const opponentDifficulty=()=>S.graduation?'easy':S.diff;
// Difficulty only weakens computer opponents. A person's seat (Hint, points lost) is always judged at full strength,
// whichever seat they sit in (pass-and-play: PR #38 review).
const cfg=p=>p%2===0||typeof isPerson==='function'&&isPerson(p)?LVL.hard:LVL[opponentDifficulty()]||LVL.medium;
const $=i=>document.getElementById(i);
const esc=s=>String(s).replace(/[&<>"']/g,c=>`&#${c.charCodeAt(0)};`);
const red=s=>s==='♥'||s==='♦';
const mate=s=>({'♠':'♣','♣':'♠','♥':'♦','♦':'♥'})[s];
const team=p=>p%2;
const cs=c=>c.r+c.s;
const fmt=x=>{const r=Math.round(x*10)/10;return (r>=0?'+':'−')+Math.abs(r).toFixed(1)};
const andList=a=>a.length<3?a.join(' and '):a.slice(0,-1).join(', ')+' and '+a.at(-1);
const TIE=0.1; // options this close to the best are shown as "about the same": 300 simulations can't separate them reliably
const optList=(opts,lbl,need=null)=>opts.map((o,i)=>`${lbl(o)} ${need?winPct(o.ev):fmt(o.ev)}${i&&opts[0].ev-o.ev<TIE*(need?pointWorth(need):1)?' (about the same)':''}`).join(', '); // need: figures are chances to win the game (#77), about the same within 0.1 points at this score
// The standard error of the mean of a-b over the same N deals (#81): how sure a gap between two options is.
function pairSE(a,b){const N=Math.min(a.length,b.length);if(N<2)return 0;let m=0,q=0;for(let i=0;i<N;i++){const d=a[i]-b[i];m+=d;q+=d*d}m/=N;return Math.sqrt(Math.max(0,(q-N*m*m)/(N-1))/N)}
const meanSE=a=>pairSE(a,a.map(()=>0));
const tieNote=(opts,lbl,need=null)=>{const t=opts.slice(1).filter(o=>opts[0].ev-o.ev<TIE*(need?pointWorth(need):1));return t.length?` Close call: ${andList([opts[0],...t].map(lbl))} are within ${TIE} points${need?' at this score':''} of each other, so any of them is a fine choice.`:''};
const eff=(c,t)=>t&&c.r==='J'&&c.s===mate(t)?t:c.s;
const pow=(c,t,led)=>c.r==='J'&&c.s===t?100:c.r==='J'&&c.s===mate(t)?99:c.s===t?50+RV[c.r]:eff(c,t)===led?RV[c.r]:0;
const val=(c,t)=>t&&eff(c,t)===t?pow(c,t,t):RV[c.r];
// Small pure rule functions, also checked directly by the fixture tests (web/tests/fixtures.js).
const round2Suits=down=>SUITS.filter(s=>s!==down.s); // round two can't name the turned-down suit
const handScore=(makerTricks,alone,defAlone=false)=>makerTricks>=3?{makers:true,pts:makerTricks===5?(alone?4:2):1}:{makers:false,pts:defAlone?4:2}; // defAlone: a lone defender (#36)
const legal=(h,led,t)=>{if(!led)return h;const f=h.filter(c=>eff(c,t)===led);return f.length?f:h};
const shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=Math.random()*(i+1)|0;[a[i],a[j]]=[a[j],a[i]]}return a};
/* ---------- fair deals (method: docs/fair-deals.md; independent checker: scripts/verify-deal.js) ---------- */
const sha256=(()=>{ // plain SHA-256 of a UTF-8 string, hex out. Constants from the cube roots of the first 64 primes.
 const P=[];for(let n=2;P.length<64;n++)if(P.every(p=>n%p))P.push(n);
 const K=P.map(p=>Math.floor((Math.cbrt(p)%1)*4294967296)|0),I=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const R=(x,n)=>x>>>n|x<<32-n;
 return s=>{const b=unescape(encodeURIComponent(s)),l=b.length,n=((l+8>>6)+1)*16,m=new Array(n).fill(0);
  for(let i=0;i<l;i++)m[i>>2]|=(b.charCodeAt(i)&255)<<24-i%4*8;
  m[l>>2]|=0x80<<24-l%4*8;m[n-1]=l*8;
  let H=[...I];
  for(let i=0;i<n;i+=16){const W=m.slice(i,i+16);let[a,b2,c,d,e,f,g,h]=H;
   for(let j=0;j<64;j++){
    if(j>15)W[j]=(R(W[j-15],7)^R(W[j-15],18)^W[j-15]>>>3)+(R(W[j-2],17)^R(W[j-2],19)^W[j-2]>>>10)+W[j-7]+W[j-16]|0;
    const t1=h+(R(e,6)^R(e,11)^R(e,25))+(e&f^~e&g)+K[j]+W[j]|0,t2=(R(a,2)^R(a,13)^R(a,22))+(a&b2^a&c^b2&c)|0;
    h=g;g=f;f=e;e=d+t1|0;d=c;c=b2;b2=a;a=t1+t2|0}
   H=[a,b2,c,d,e,f,g,h].map((v,k)=>v+H[k]|0)}
  return H.map(v=>(v>>>0).toString(16).padStart(8,'0')).join('')}})();
function newKey(){const a=new Uint8Array(32);if(globalThis.crypto?.getRandomValues)crypto.getRandomValues(a);else for(let i=0;i<32;i++)a[i]=Math.random()*256|0;return [...a].map(x=>x.toString(16).padStart(2,'0')).join('')}
// Fisher-Yates over ALL (9♠ … A♦), drawing 32-bit numbers from SHA-256("<key>:<id>:<hand>:<block>"), rejecting the top sliver.
function fairDeck(key,id,hand){const d=[...ALL];let blk=0,w=[];
 const next=()=>{if(!w.length){const h=sha256(`${key}:${id}:${hand}:${blk++}`);for(let i=0;i<64;i+=8)w.push(parseInt(h.slice(i,i+8),16))}return w.shift()};
 for(let i=d.length-1;i>0;i--){const n=i+1,lim=Math.floor(4294967296/n)*n;let u;do u=next();while(u>=lim);const j=u%n;[d[i],d[j]]=[d[j],d[i]]}
 return d}
// Both deal checks on a hand's record once the hand is over (played out or redealt: it has a result; only that gates it,
// never the key's presence): the key's SHA-256 is the deal code, and the key deals exactly the recorded cards. Used by the Deal check
// panel and the table's checkmark. null: the hand is still on (true pending). {unavailable:true}: the hand is over but
// its proof (key, shuffle ID, hand number or recorded deal) is missing or malformed, so nothing can be verified.
const isStr=v=>typeof v==='string';
function checkFair(rec){if(!rec||typeof rec!=='object')return {unavailable:true};
 if(!rec.result)return null; // the hand is still on: pending, whatever the record holds (a key there early is never shown or checked)
 const f=rec.fair;
 if(!f||typeof f!=='object'||!isStr(f.key)||!f.key||!isStr(f.id)||!Number.isInteger(f.hand)||f.hand<1)return {unavailable:true};
 try{const code=isStr(f.code)&&sha256(f.key)===f.code,dk=fairDeck(f.key,f.id,f.hand),h=rec.deal.hands;
  // engine 3 and later (#32) keep the three cards left after the deal, which a farmer's swap brings into play: they must
  // be exactly the deck's next three. A record needs them when it says engine 3 or later, holds a swap, or holds a kitty
  // at all, so a lowered or missing engine number can't skip the check (PR #74 review); only a genuine older record,
  // with neither a kitty nor a swap, is checked without them.
  const kit=rec.deal.kitty,needKit=rec.engine>=3||kit!==undefined||Array.isArray(rec.acts)&&rec.acts.some(a=>a&&a.a==='swap');
  const kitOk=!needKit||Array.isArray(kit)&&kit.length===3&&kit.every((c,k)=>c===dk[21+k].id);
  const deal=h.length===4&&h.every((x,i)=>x.length===5&&x.every((c,k)=>c===dk[i*5+k].id))&&rec.deal.up===dk[20].id&&kitOk;
  return {code,deal}}catch(e){return {unavailable:true}}}
// The public result of those checks for the table: null (pending), 'verified', 'failed' or 'unavailable'.
const fairStatus=rec=>{const c=checkFair(rec);return !c?null:c.unavailable?'unavailable':c.code&&c.deal?'verified':'failed'};
const RN={J:'Jack',Q:'Queen',K:'King',A:'Ace'};
const cardName=c=>`${RN[c.r]||c.r} of ${SN[c.s]}`;
const announce=t=>{const e=$('sr');if(e)e.textContent=t}; // polite live region, read by screen readers
const handTxt=(h,t)=>[...h].sort((a,b)=>val(b,t)-val(a,t)).map(cs).join(' ');

let S={score:[0,0],dealer:Math.random()*4|0,stick:true,alone:true,diff:'medium',learn:[null,null,null],sid:'',hand:0};
let H=null,act=null,pick=null,pend=null,gen=0,lastRecord=null;
// The rules engine's version, saved in every hand record (#53). Raise it when a rule, a move's form or the record's
// meaning changes, so a server and its phones can check they agree and an old record is replayed knowing what made it.
// Records from before versions have none and still replay. `v` stays the record's layout version.
// 2 (#33): house-rule calls before bidding ('declare' acts) and the same dealer dealing again after one.
// 3 (#32): farmer's hand, with a three-card swap ('swap' acts) and the kitty in the deal record.
// 4 (#34): no ace, no face, no trump, a call after trump is named ('declare' acts with after:'trump').
// 5 (#36): defend alone against a loner ('defend' acts), two seats sitting out, a lone defender's euchre worth 4.
// 6 (#70): claim the rest ('claim' acts; the claimed tricks then play out automatically).
const ENGINE=6;
// Who owns each saved setting (#54). Online, the server keeps the table's share and each phone keeps its own.
// - Table rules: the same for every player, saved in each hand record, and changed only between hands (a change
//   waits in S.pending). Online the table owner sets them and the server enforces them. Fairness policy goes with
//   them: whether Hint and coaching are offered (graduation now; ranked play later) and whether table talk is
//   allowed (never in graduation, ranked or online play) are the table's to decide, never a device's.
// - Device preferences: looks and sounds. A device setting may hide something the table allows, never grant it.
// - Table state: the game in progress (score, dealer, hand count, this game's target, seats, rule changes waiting).
// - Player data: this person's own lessons, graduation, stats and scorekeeper.
// web/tests/tableview.js checks every saved key has exactly one owner.
const SETTING_OWNERS={
 table:['target','nextTarget','stick','alone','canadian','tableTalk','diff','aceNoFace','farmer','noTrump','defendAlone','claim'],
 device:['cardPair','cardColors','revealSound','speed','claimShow','coaching'],
 state:['score','dealer','hand','gameTo','pending','table','sid','dailyOn','live','ended','_era'], // live: the hand in progress (#122)
 player:['learn','graduated','graduation','stats','keeper','daily','grades']};
// '' when this engine can replay the record; otherwise why not. A record with no version predates versions and replays.
const engineProblem=rec=>{const e=rec.engine;if(e===undefined)return '';if(!Number.isSafeInteger(e)||e<1)return `The record's engine version (${JSON.stringify(e)}) isn't valid, so it can't be replayed here.`;return e>ENGINE?`Recorded by a newer engine (${e}) than this one (${ENGINE}): it can't be replayed here.`:''};
const engineNote=rec=>rec.engine===undefined?'Recorded before engine versions (engine 0).':engineProblem(rec);

let erased=false; // set once Erase all has removed the save: nothing may write it back before the page reloads (#131)
// The save's era (PR #153 review): an id kept inside the save (S._era), new whenever a page starts with no save.
// Before each write a page checks the stored save is still its own era: if it's gone (erased) after this page had
// saved, or now belongs to another era (erased, then started afresh elsewhere), it stops instead of writing. So a tab,
// or a Claude page's copy of the state, from before an erase can't put the old save back, however late it hears.
let hadSave=false;
// Erased eras (PR #153 review): Erase all first notes the save's era in a second small entry, then removes the save. A
// save of a noted era is never loaded and never written again, so a tab whose write lands after the erase (between
// its check and its write, before it hears) leaves only a save that is thrown away. No game data is in the note.
const GONE_KEY='euchre1-erased';
function goneEras(){try{const g=JSON.parse(localStorage.getItem(GONE_KEY)||'null');return g&&Array.isArray(g.eras)?g.eras.filter(x=>typeof x==='string'):[]}catch(e){return []}}
function staleStop(){if(erased)return;erased=true;gen++;try{openSheet('Your data','<p>This game\'s data was erased in another tab or window. The game is restarting.</p>')}catch(x){}try{location.reload()}catch(x){}}
function save(){if(erased)return;S.live=liveSnap();try{const cur=localStorage.getItem('euchre1');
 if(S._era&&(goneEras().includes(S._era)||(cur==null?hadSave:cur.indexOf('"_era":"')>=0&&cur.indexOf('"_era":"'+S._era+'"')<0))){staleStop();return}
 localStorage.setItem('euchre1',JSON.stringify(S));if(!hadSave){const b=localStorage.getItem('euchre1');hadSave=!!b&&b.indexOf('"_era":"'+S._era+'"')>=0}}catch(e){}}
// Exact resume (#122): a hand in progress is saved with every move, so a reload, a republish or the app being closed
// picks it up exactly where it was: the same deal (from the same key), and every move made so far played back in
// order, without pauses, through the same rules as the first time. Nothing is dealt again, counted again or asked
// again. Your grades, the computer players' reasons (Why?) and which hints you used come back as they were. Single-player
// and pass-and-play hands are kept; pass and play opens covered, asking for the phone to be passed to whoever plays
// next, since nobody can be known to be holding it after a reload (holder -1). Table talk is kept too (below). The daily deal and tables
// with other devices start as before for now. Anything that doesn't match (another game, score, dealer or version) is ignored, and a move that
// doesn't fit where the hand is stops the playback there: the hand goes on live from that point.
const handRules=()=>({stick:S.stick,alone:S.alone,canadian:!!S.canadian,diff:opponentDifficulty(),target:gameTarget(),tableTalk:tableTalkOn(),aceNoFace:!!S.aceNoFace,farmer:farmerForm(S),noTrump:!!S.noTrump,defendAlone:!!S.defendAlone,claim:!!S.claim}); // the rules a hand is played under, as its record keeps them
let resumeFrom=null,replayQ=null,replaySrc=null,replayH=null,replayFed=null,replayI=0;
// What the moves alone don't rebuild (your grades, the computer players' reasons, the hints and guides you used) is
// saved with a mark after each move: how much of each there was once that move was made. Playing back move i puts
// back exactly what there was after move i, so a playback that stops early (a saved move that doesn't fit) leaves
// nothing from moves that weren't played (#154 review).
// Table talk: the faces come back by drawing the same faces again (the kept draws, above), the Start bidding steps
// already answered are skipped, and once the hand is back where it was saved (as many moves and face draws), the
// faces as they were then, people's own picks included, and the whole face history are put back.
let faceFinal=null,resumeSrc=null;
function facesAtSave(){const L=faceFinal;if(!L||!H||!H.record)return;
 if(H.record.acts.length>L.acts.length||(H.sysSnaps|0)>L.sysSnaps){faceFinal=null;H.ttSkip=0;return} // gone past where it was saved (a playback that stopped early): give up on putting faces back
 if(H.record.acts.length!==L.acts.length||(H.sysSnaps|0)!==L.sysSnaps)return;
 faceFinal=null;H.record.faceLog=L.faceLog.map(e=>({...e}));if(H.record.faceLog.length===0)delete H.record.faceLog;
 if(H.faces||L.faces)H.faces=L.faces&&L.faces.map(f=>f&&{...f})}
const markNow=()=>({m:H.mine.length,l:H.log.length,h:H.hinted?H.hinted.size:0,g:H.guided?H.guided.size:0});
function liveSnap(){try{
 if(H&&(H.phase==='done'||H.record&&H.record.result))return null; // scored, or ended in a redeal (already tallied, PR #155 review): nothing to resume
 if(resumeSrc&&resumeSrc.H===H){if(replayQ||faceFinal||H.ttSkip>0)return resumeSrc.L;resumeSrc=null} // still being put back (moves, faces, Start bidding steps): the saved hand still stands
 if(!H||!H.record||!H.fair||Object.values(remote.seats).some(Boolean))return null;
 return {v:1,engine:ENGINE,sid:S.sid,hand:S.hand,dealer:H.record.dealer,score:[...H.record.score],key:H.fair.key,at:H.record.at,settings:H.record.settings,acts:H.record.acts.map(a=>({...a})),
  mine:H.mine,log:H.log,hinted:[...(H.hinted||[])],guided:[...(H.guided||[])],marks:H.marks||[],table:S.table||null,
  tape:faceTape.out.slice(),ttGo:H.ttGo|0,sysSnaps:H.sysSnaps|0,faceLog:H.record.faceLog||[],faces:H.faces||null,daily:H.record.daily?{date:H.record.daily.date,n:H.record.daily.n,first:H.record.daily.first}:null}}catch(e){return null}}
// After a resume, the farmer's swap counts as helped if a restored Hint or guide was for one of its picks (PR #155
// review): their keys name the phase (adviceKey).
function swapHelpBack(){const sw=k=>String(k).split(':')[4]==='swap';H.swapHelp=[...(H.hinted||[])].some(sw)?'hint':[...(H.guided||[])].some(sw)?'auto':null}
// The daily deal resumes too (#122, David's choice: an interrupted first try carries on as the first try): only the
// same day's same deal, as the same try, dealt from the date's own key.
const dailyMatch=L=>{const D=S.dailyOn,Y=L.daily;return !!D&&!!Y&&typeof Y==='object'&&Y.date===D.date&&Y.n===D.n&&Y.first===!!D.first&&L.key===dailyKey(D.date,D.n)};
const ACT_KINDS=['bid','discard','play','claim','declare','defend','swap'];
function takeResume(){const L=resumeFrom;resumeFrom=null;
 if(!L||L.v!==1||L.engine!==ENGINE||L.sid!==S.sid||L.hand!==S.hand||(S.hand|0)<1||L.dealer!==S.dealer||!Array.isArray(L.score)||L.score[0]!==S.score[0]||L.score[1]!==S.score[1]||(S.dailyOn?!dailyMatch(L):L.daily!=null)||!isStr(L.key)||!Array.isArray(L.acts))return null;
 if(JSON.stringify(L.table===undefined?null:L.table)!==JSON.stringify(S.table||null))return null; // the same seats: who is a person, and their names
 const rules=o=>JSON.stringify({...o,target:0}); // the target is read live at the hand's end (it may change at 0–0, #37), so it isn't part of the match
 if(!L.settings||rules(L.settings)!==rules(handRules()))return null; // checked before anything is dealt: rules that differ mean a new hand, newly counted (#154 review)
 if(!Array.isArray(L.mine)||!Array.isArray(L.log)||!Array.isArray(L.hinted)||!Array.isArray(L.guided)||!Array.isArray(L.marks)||L.marks.length!==L.acts.length)return null;
 if(!L.acts.every(a=>a&&typeof a==='object'&&Number.isInteger(a.p)&&a.p>=0&&a.p<4&&ACT_KINDS.includes(a.a)))return null;
 let pm={m:0,l:0,h:0,g:0};for(const k of L.marks){if(!k||['m','l','h','g'].some(f=>!Number.isSafeInteger(k[f])||k[f]<pm[f]))return null;pm=k}
 if(pm.m>L.mine.length||pm.l>L.log.length||pm.h>L.hinted.length||pm.g>L.guided.length)return null;
 if(![...L.hinted,...L.guided].every(isStr))return null;
 if(!L.settings.tableTalk)for(const [k,v] of [['tape',[]],['ttGo',0],['sysSnaps',0],['faceLog',[]],['faces',null]])if(L[k]===undefined)L[k]=v; // saved before table talk was kept (#154, #156): nothing of it to put back
 if(!Array.isArray(L.tape)||!L.tape.every(v=>typeof v==='number'&&v>=0&&v<1)||!Number.isSafeInteger(L.ttGo)||L.ttGo<0||L.ttGo>8||!Number.isSafeInteger(L.sysSnaps)||L.sysSnaps<0||!Array.isArray(L.faceLog)||!(L.faces===null||Array.isArray(L.faces)&&L.faces.length===4))return null; // table talk (#122)
 const faceOk=f=>f===null||!!f&&typeof f==='object'&&typeof f.face==='string'&&Object.prototype.hasOwnProperty.call(FACES,f.face)&&typeof f.bluff==='boolean'&&(f.chosen===undefined||f.chosen===true)&&Object.keys(f).every(k=>['face','bluff','chosen'].includes(k));
 const framesOk=a=>Array.isArray(a)&&a.length===4&&a.every(faceOk);
 if(L.faces!==null&&!framesOk(L.faces))return null;
 if(!L.faceLog.every(e=>e&&typeof e==='object'&&Number.isSafeInteger(e.at)&&e.at>=0&&e.at<=L.acts.length&&framesOk(e.faces)))return null; // every face a real one, or the save deals a new hand (#158 review)
 return L}
function resumeInto(L){ // after the deal: the moves are played back, each putting back what there was after it
 H.record.at=L.at;faceTape.in=L.tape.slice();H.ttSkip=L.ttGo;faceFinal=L;resumeSrc={L,H};facesAtSave();if(L.acts.length){replayQ=L.acts.map(a=>({...a}));replaySrc=L;replayH=H;replayI=0}
 else{H.hinted=new Set(L.hinted);H.guided=new Set(L.guided)}swapHelpBack()} // no move yet: only a hint or guide for the first decision, already counted (#154 review)
function replayUpTo(L,i){const last=i===L.acts.length-1,k=L.marks[i],cut=(a,n)=>last?a.slice():a.slice(0,n); // after the last move: all of it (a hint already taken for the next decision too)
 H.mine=cut(L.mine,k.m);H.log=cut(L.log,k.l);H.hinted=new Set(cut(L.hinted,k.h));H.guided=new Set(cut(L.guided,k.g));swapHelpBack()}
const REPLAY_KIND={bid1:a=>a.a==='bid'&&a.r===1,bid2:a=>a.a==='bid'&&a.r===2,discard:a=>a.a==='discard',play:a=>a.a==='play'||a.a==='claim',declare:a=>a.a==='declare'&&!!a.after===!!H.trump,defend:a=>a.a==='defend',swap:a=>a.a==='swap'};
function replayMove(p,dec){if(!replayQ)return null;if(H!==replayH){replayStop();return null} // only the hand it was saved for
 const a=replayQ[0];
 if(!a||a.p!==p||!REPLAY_KIND[dec.kind]||!REPLAY_KIND[dec.kind](a)){replayBroke();return null}
 const L=replaySrc,i=replayI++;replayQ.shift();replayFed=true;if(!replayQ.length)replayStop();
 const commit=()=>{replayUpTo(L,i);if(a.a!=='play')return undefined; // accepted: put back what there was after this move
  for(let j=H.log.length-1;j>=0;j--)if(H.log[j].p===p&&H.log[j].card===a.c)return j;return undefined}; // a card's reason (Why?)
 if(a.a==='claim')return {c:'claim',commit};
 return a.c!=null?{c:a.c,commit}:{v:a.v,commit}}
function replayStop(){replayQ=null;replaySrc=null;replayH=null}
// A saved move that doesn't fit stops the playback (the hand goes on live from there), but a daily first try can't
// carry on that way: the moves it had made were not all put back, so it is practice from the start at 0–0, and the
// first try stays started and unfinished (PR #159 review).
function replayBroke(){replayStop();const D=S.dailyOn;
 if(D&&D.first&&H&&H.record&&H.record.daily&&H.record.daily.first&&H.record.result==null){dailyPractice();gen++;setTimeout(run,0);throw 'x'}}
// replayFed stays set until the move it fed is recorded, even when that was the last one
const replaying=()=>!!replayQ&&H===replayH
function recAct(a){
 if(replayFed)replayFed=null; // the move just played back
 else if(replaying()){const q=replayQ[0],L=replaySrc,i=replayI; // a move the game makes by itself (the cards after a claim): it is the next saved one
  if(q&&q.p===a.p&&q.a===a.a&&q.c===a.c&&q.v===a.v){replayQ.shift();replayI++;replayUpTo(L,i);if(!replayQ.length)replayStop()}else replayBroke()}
 H.record.acts.push(a);(H.marks=H.marks||[]).push(markNow());facesAtSave();
 if(resumeSrc&&resumeSrc.H===H&&H.record.acts.length>resumeSrc.L.acts.length){H.ttSkip=0;faceFinal=null;resumeSrc=null} // past where it was saved: anything still waiting to be put back is dropped, and the hand saves as it goes (#158 review)
 save()} // every move is saved as it is made, with its mark
// Which tab is showing. Since #123 a hand pauses behind Learn or Score (the pause gate below); anything that takes over the
// screen (a pass-and-play handoff, which closes panels) waits until Play is showing again (PR #40 review).
let mode='play',toPlay=[];
// The game is checked again once the wait is over, not when it is released: Play can be shown and a new game started
// in the same moment (Start graduation game), and the old hand must not carry on in the new one (PR #40 recheck).
function whenPlay(){if(mode==='play')return Promise.resolve();const g=gen;return new Promise(res=>toPlay.push(res)).then(()=>{if(g!==gen)throw 'x'})}
const playSay=t=>{if(mode==='play')announce(t)}; // Play's own announcements stay quiet on other tabs
// The pause gate (#123): an offline game moves only while its table is on screen. Away from Play (Learn, Score) or
// with Settings open over the table, the game stops at its next step: no beat ends, no seat is asked, no card can be
// tapped. It goes on from exactly there when the table shows again, once. Nothing is skipped, repeated or redrawn,
// since a held step just hasn't happened yet. A table with seats on other devices never pauses: their deadlines are
// the table's (#54, #127). A new game drops whatever was held, like any wait.
const holds=new Set();let gateWaiters=[];
const gateShut=()=>(mode!=='play'||holds.size>0)&&!Object.values(remote.seats).some(Boolean);
async function gate(){const g=gen;while(gateShut()){await new Promise(res=>gateWaiters.push(res));if(g!==gen)throw 'x'}} // checked again on every wake: going from one pause to another (Settings to Score) never lets a step through
function openGate(){if(gateShut())return;const w=gateWaiters;gateWaiters=[];queueMicrotask(()=>w.forEach(f=>f()))} // released after the change that opened it is complete
function hold(why,on){if(on)holds.add(why);else holds.delete(why);openGate()}
// The app in the background (another app, the phone locked, another browser tab): the game waits there too, so
// nothing happens while nobody can see it (#123). Seats on other devices still never pause.
if(typeof document!=='undefined'&&typeof document.addEventListener==='function'){document.addEventListener('visibilitychange',()=>hold('hidden',!!document.hidden));if(document.hidden)holds.add('hidden')} // a page opened or reloaded in the background starts held (no event comes until it shows)
function showSettings(on){$('settings').hidden=!on;$('gear').setAttribute('aria-expanded',String(on));hold('settings',on);routeSync()}
// Points to win (#37). A change waits for the next game unless nothing has been scored yet, since changing the
// target mid-game could decide who has already won. Graduation games are always to 10, so the bar stays the same.
const TARGETS=[5,7,10,11,15];
// S.gameTo is the target of the game in progress, fixed when that game starts, so the result screen of a finished
// game (graduation included) still shows the target it was played to (PR #41 review).
const gameTarget=()=>TARGETS.includes(S.gameTo)?S.gameTo:S.graduation?10:TARGETS.includes(S.target)?S.target:10;
const setGameTo=()=>{S.gameTo=S.graduation?10:TARGETS.includes(S.target)?S.target:10};
function startNextTarget(){if(S.nextTarget!=null){if(TARGETS.includes(S.nextTarget))S.target=S.nextTarget;delete S.nextTarget}if(typeof suggestPair==='function')suggestPair(TARGETS.includes(S.target)?S.target:10)}
/* ---------- Table talk (#28): computer players' faces, from their own hands only ---------- */
// After trump is called, each computer player in the hand shows a face: confident, worried or a poker face. The face
// comes only from that player's own cards and the trump suit (pickFace takes nothing else), plus a random bluff whose
// chance rises with the player's level. Partners and opponents work the same way. Computer players don't read faces,
// so faces never change anyone's play. Off by default; never in graduation or ranked games.
const FACES={strong:['😏','looks confident','looked confident','look confident'],weak:['😬','looks worried','looked worried','look worried'],neutral:['😐','has a poker face','had a poker face','have a poker face']};
const TT_BLUFF={easy:.06,medium:.12,hard:.2}; // chance a face is a bluff (one of the other two), by the player's level
const tableTalkOn=(st=S)=>!!st.tableTalk&&!st.ranked&&!st.graduation; // ranked play (future) and graduation never have it
function talkStrength(hand,t){let s=0;for(const c of hand){if(eff(c,t)===t)s+=c.r==='J'?(c.s===t?3:2.5):{A:2,K:1.5,Q:1.2,'10':1,'9':1}[c.r];else if(c.r==='A')s+=1}return s}
const honestFace=(hand,t)=>{const x=talkStrength(hand,t);return x>=6?'strong':x<=2.5?'weak':'neutral'};
const lvOf=c=>c===LVL.easy?'easy':c===LVL.medium?'medium':'hard',levelOf=p=>lvOf(cfg(p));
function pickFace(hand,t,level,rnd=Math.random){const h=honestFace(hand,t);if(rnd()<TT_BLUFF[level]){const o=['strong','weak','neutral'].filter(x=>x!==h);return {face:o[rnd()*2|0],bluff:true}}return {face:h,bluff:false}}
// Faces use their own random numbers, so switching table talk on or off never shifts the computer players' draws.
// Table talk's faces draw from this (#122): each draw is kept with the hand, so a resumed hand draws the very same faces
// again, in order, before any new ones.
let faceTape={in:[],out:[]}; // this hand's draws: kept apart from the game state, which a seat's face never reads
const cosmeticRandom=()=>{let v;if(faceTape.in.length)v=faceTape.in.shift();else{const a=new Uint8Array(4);crypto.getRandomValues(a);v=((a[0]<<24|a[1]<<16|a[2]<<8|a[3])>>>0)/4294967296}
 faceTape.out.push(v);return v};
// Table talk during bidding (#49). Faces shown before trump is called sway how readily computer players call:
// a partner's 😬 raises the bar to call, 😏 lowers it (strong weighting for now; one table, so it can become a menu
// option). What a player reads depends on its level: Easy ignores faces, Medium reads only its partner, Hard (and
// your partner) also reads opponents at half weight the other way round (an opponent's 😏 means they're strong in
// that suit). Forced calls (stick the dealer) and strong hands are unaffected beyond the bar. Faces clear when the up
// card is turned down, and again when trump is called (play faces are about the trump suit).
const TT_SWAY={weak:.6,strong:-.4,neutral:0};
function sway(p,state=H,lv=levelOf(p)){const out={d:0,from:[]};if(!state||!state.faces||!(state.phase==='bid1'||state.phase==='bid2')||!state.record?.settings?.tableTalk)return out;
 if(lv==='easy')return out;
 const add=(q,w)=>{const f=state.faces[q];if(!f||!TT_SWAY[f.face])return;const x=TT_SWAY[f.face]*w;out.d+=x;out.from.push([q,f.face,x])};
 add((p+2)%4,1);if(lv==='hard'){add((p+1)%4,-.5);add((p+3)%4,-.5)}return out}
const swayText=b=>b.sway&&b.sway.from.length?` Table talk: ${b.sway.from.map(([q,f,x])=>`${faceText(q,f,true)} (${fmt(x)})`).join(', ')}, so the bar to call was ${fmt(b.bar)}.`:'';
// A computer player's face during bidding, from its own cards and the public bidding: round one, its strength if the
// up card's suit were trump (the dealer counts the up card it would pick up); round two, its best suit that's left.
function bidFace(V,r){const p=V.seat,h=V.hand.map(byId),up=byId(V.up);let x;if(r===1){const t=up.s;x=honestFace(p===V.dealer?[...h,up]:h,t)}
 else{const best=round2Suits(up).map(s=>[s,talkStrength(h,s)]).sort((a,b)=>b[1]-a[1])[0][0];x=honestFace(h,best)}
 const lvl=lvOf(cfgV(V,p)),rnd=cosmeticRandom;if(rnd()<TT_BLUFF[lvl]){const o=['strong','weak','neutral'].filter(y=>y!==x);return {face:o[rnd()*2|0],bluff:true}}return {face:x,bluff:false}}
function faceSnap(sys=true){if(!H.record)return;if(sys)H.sysSnaps=(H.sysSnaps|0)+1;(H.record.faceLog=H.record.faceLog||[]).push({at:(H.record.acts||[]).length,faces:H.faces?H.faces.map(f=>f&&{...f}):[null,null,null,null]});if(sys){facesAtSave();save()}}
async function bidFaces(r){if(!H.record?.settings?.tableTalk)return;
 H.faces=[0,1,2,3].map(p=>isPerson(p)?null:bidFace(seatView(p),r));faceSnap();render();
 const said=[0,1,2,3].filter(p=>H.faces[p]).map(p=>faceText(p,H.faces[p].face)).join('. ');if(said)playSay(`Table talk: ${said}.`);
 // a person whose computer partner bids before them gets a moment to show a face first
 const d=S.dealer,order=[1,2,3,4].map(i=>(d+i)%4);
 for(const h of order){const q=(h+2)%4;if(seatKind(h)!=='here'||isPerson(q)||order.indexOf(q)>order.indexOf(h))continue;
  if(H.ttSkip>0){H.ttSkip--;H.ttGo=(H.ttGo|0)+1;continue} // answered before a reload (#122)
  await handTo(h);H.turn=h;H.msg=r===1?`Table talk: show ${name(q)} a face before bidding starts? ${cs(H.up)} is turned up.`:`Table talk: show ${name(q)} a face for round two?`;
  await ask(H.msg,[['go','Start bidding','pri']],false,true);H.ttGo=(H.ttGo|0)+1;save()}}
const faceText=(p,f,past)=>`${name(p)} ${FACES[f][past?2:verb(p,3,1)]}`; // "You look confident", "West looks confident"
// People pick their own face (any time during play, or none): the same three faces the computer players use. It is
// shown to the table and kept in the record; computer players don't read it, like any other face.
// Whether seat V.seat may show a face now, from its own view: table talk is on for this hand (faces exist), the phase is
// bidding or play, the seat is a person and not sitting out, and its cards aren't covered for a handoff.
const canPickFaceV=(V,U)=>!!(V.faces&&['bid1','bid2','play'].includes(V.phase)&&V.table.seats[V.seat].human&&V.sit!==V.seat&&V.dsit!==V.seat&&!U.cover);
const nameV=(V,p)=>V.table.seats[p].name;
const faceTextV=(V,p,f)=>`${nameV(V,p)} ${FACES[f][p===0&&!V.table.pnp?3:1]}`; // as faceText, from the view
const canPickFace=()=>!!H&&canPickFaceV(seatView(view),{cover:covered()});
// A face pick is a public event, checked like a move (#54): it must come from a person's seat that may show a face now
// (see canPickFaceV), with a face that exists or null to clear it. Online, the server would also check the seat is
// the sender's. Returns why it was refused, or null once applied and snapshotted for the replay.
function faceEvent(p,f){
 if(!H||!Number.isInteger(p)||p<0||p>3)return 'no such seat';
 if(f!==null&&(typeof f!=='string'||!Object.prototype.hasOwnProperty.call(FACES,f)))return `no face ${typeof f==='string'?JSON.stringify(f):typeof f}`;
 // on this device only the seat holding it, cards uncovered, speaks (online: the sender's own seat, checked by the server)
 if(p!==view||covered())return `seat ${p} isn't the one holding this device`;
 if(!canPickFaceV(seatView(p),{cover:false}))return `seat ${p} can't show a face now`;
 H.faces[p]=f===null?null:{face:f,bluff:false,chosen:true};faceSnap(false);save();return null} // a person's own face: saved at once (#122)
function pickMyFace(f){if(!canPickFace()||!FACES[f])return;const cur=H.faces[view];
 if(faceEvent(view,cur&&cur.face===f&&cur.chosen?null:f))return; // picking your face again clears it
 render();announce(H.faces[view]?`${faceText(view,f)}.`:'Face cleared.');$('facepick')?.querySelector?.(`[data-face="${f}"]`)?.focus?.()}
function tableTalk(){H.faces=null;if(!H.record||!H.record.settings||!H.record.settings.tableTalk)return;
 H.faces=[0,1,2,3].map(p=>isPerson(p)||H.sit===p||H.dsit===p?null:trumpFace(seatView(p)));
 H.record.faces=H.faces.map(f=>f&&{...f});faceSnap(); // faces as play began (trump faces; bidding faces end here)
 const said=[0,1,2,3].filter(p=>H.faces[p]).map(p=>faceText(p,H.faces[p].face)).join('. ');if(said)playSay(`Table talk: ${said}.`)}
/* ---------- Scoring cards (#42, #51): two real cards laid as players keep score at a table ---------- */
// Each team keeps score with two small cards of its colour. The score is the pips you can see: one card covers part of
// the other, and with 2 and 3 to 10 a card turned sideways marks the five already counted. Corner indices don't count.
// Pairs per points to win. 2 and 3 to 10 goes round twice (0-5 upright, 5-10 with a sideways card), as in David's
// reference. To 15 there is no pair: no one card can cover a 7 or an 8 so that 1, 3 or 4 of its pips show (#51).
const CARD_PAIRS={5:[[2,3]],7:[[3,4]],10:[[2,3],[6,4],[5,5]],11:[[5,6]],15:[]};
function pairFor(T){return pairWith(T,S.cardPair)}
function pairWith(T,pair){if(pair==='none')return null;const o=CARD_PAIRS[T]||CARD_PAIRS[10];return o.find(p=>p.join('-')===pair)||o[0]||null}
// Auto-suggest: when the points to win change, a chosen pair that no longer fits becomes the first pair that does
// (with none for that target, the choice is kept for when one fits again).
function suggestPair(T){const o=CARD_PAIRS[T]||[];if(S.cardPair&&S.cardPair!=='none'&&o.length&&!o.some(p=>p.join('-')===S.cardPair))S.cardPair=o[0].join('-')}
// A scheme: the two cards (a ≤ b), how many rounds, and the most it can show.
// To 15 no pair of cards can show every score by covering pips (see build notes), so a game to 15 keeps score in
// numbers (David, #64).
function schemeOf(T,pair){const p=pairWith(T,pair);if(!p)return null;const a=Math.min(...p),b=Math.max(...p),cycles=a===2&&b===3&&T===10?2:1;return {key:p.join('-')+'/'+cycles,pair:p,a,b,cycles,cap:(a+b)*cycles}}
const teamRedWith=(t,colors)=>(t===0)!==(colors==='br'),teamRed=t=>teamRedWith(t,S.cardColors); // default: red cards for Us (N–S), black for Them (E–W)
// Where a cover card lies over an upright face card of rank r (centre 0,0, card units 240×336) so that exactly k of
// its pips show: COVER[r][k-1] = [x, y, turn in degrees]. Found by search over every place and turn, keeping each pip
// at least 4 units clear of the cover's edge (web/tests/scoring.js checks this against the card art). k = r: beside.
const COVER={2:[[0,114,0],[166,0,0]],3:[[0,114,0],[0,214,0],[166,0,0]],4:[[62,32,30],[0,114,0],[114,114,0],[220,0,0]],
 5:[[62,32,30],[0,114,0],[0,214,0],[114,214,0],[220,0,0]],6:[null,[0,114,0],[114,0,0],[114,114,0],[114,214,0],[220,0,0]]};
const SIDEWAYS=[[0,66,90],[214,0,90]]; // a sideways 3 over an upright 2: one pip of the 2 showing, or the 2 clear
const CW=240,CH=336;
// How the two cards lie at score n: [the a card, the b card], each {r, x, y, a: turn, up: face up, z: on top}.
// Round one: the a card is uncovered pip by pip under the b card face down; then the b card (and, for 4 and 6, the
// 4 face down covering it); then the b card on top uncovers the a card again. Round two (2 and 3 to 10) is the same
// with the cover lying sideways. A card that is hidden turns over out of sight.
function scorePose(sc,n){const {a,b}=sc;n=Math.max(0,Math.min(n|0,sc.cap));
 const P=(r,[x,y,t],up,z)=>({r,x,y,a:t,up,z}),O=[0,0,0],cov=(r,k)=>COVER[r][k-1];
 if(sc.cycles===2&&n>=a+b){const m=n-a-b;
  if(m===0)return [P(a,O,false,0),P(b,SIDEWAYS[0],false,1)]; // 5: both backs, the sideways card marks five
  if(m<a)return [P(a,O,true,0),P(b,SIDEWAYS[0],false,1)];
  if(m===a)return [P(a,O,true,1),P(b,SIDEWAYS[1],false,0)];
  if(m===b)return [P(a,SIDEWAYS[1],false,0),P(b,O,true,1)];
  if(m<a+b)return [P(a,O,true,0),P(b,SIDEWAYS[m-b-1],true,1)];
  return [P(a,O,true,0),P(b,SIDEWAYS[1],true,1)]}
 if(n===0)return [P(a,O,false,0),P(b,O,false,1)];
 if(n<a)return [P(a,O,true,0),P(b,cov(a,n),false,1)];
 if(n===a)return [P(a,O,true,1),P(b,O,true,0)];
 if(n<b)return [P(a,cov(b,n),false,1),P(b,O,true,0)];
 if(n===b)return [P(a,O,true,0),P(b,O,true,1)];
 return [P(a,O,true,0),P(b,cov(a,n-b),true,1)]}
const corners=c=>{const t=c.a*Math.PI/180,co=Math.cos(t),si=Math.sin(t);return [[-1,-1],[1,-1],[1,1],[-1,1]].map(([u,v])=>[c.x+u*CW/2*co-v*CH/2*si,c.y+u*CW/2*si+v*CH/2*co])};
const boxes={};
function scoreBox(sc){if(boxes[sc.key])return boxes[sc.key];const pts=[];for(let n=0;n<=sc.cap;n++)for(const c of scorePose(sc,n))pts.push(...corners(c));
 const xs=pts.map(p=>p[0]),ys=pts.map(p=>p[1]);return boxes[sc.key]={x0:Math.min(...xs),y0:Math.min(...ys),w:Math.max(...xs)-Math.min(...xs),h:Math.max(...ys)-Math.min(...ys)}}
// The moves from one score to the next. When the cards change which is on top, the one that moves more first slides
// clear to the right (a card can't pass through another), then settles on its new layer.
function scoreFrames(sc,from,to){const A=scorePose(sc,from),B=scorePose(sc,to);
 if((A[0].z>A[1].z)===(B[0].z>B[1].z))return [B];
 const d=i=>Math.hypot(B[i].x-A[i].x,B[i].y-A[i].y),i=d(0)>=d(1)?0:1,o=1-i,right=Math.max(...corners(B[o]).map(p=>p[0]));
 const lift=B.map((c,j)=>({...c,z:A[j].z}));const half=Math.max(...corners({...lift[i],x:0,y:0}).map(p=>p[0]));lift[i]={...lift[i],x:right+half+12};lift.mid=from;return [lift,B]} // lift.mid: on the way from that score
// How far right a slide clear reaches past the resting cards (reserved where cards move, so a move never spills over)
const lifts={};
function liftRight(sc){if(lifts[sc.key]!=null)return lifts[sc.key];let r=-Infinity;for(let n=0;n<sc.cap;n++)for(const f of scoreFrames(sc,n,n+1))for(const c of f)r=Math.max(r,...corners(c).map(p=>p[0]));return lifts[sc.key]=r}
const SUITS2={r:['♥','♦'],b:['♠','♣']};
// The cards' markup at a height of px; the same two elements every time, so a browser can move them smoothly.
// x: this device's game speed (#80), for how long each move takes
function scoreCards(sc,pose,red,px,room,x=1){const box=scoreBox(sc),k=px/box.h,su=SUITS2[red?'r':'b'];
 const cards=pose.map((c,i)=>{const s=su[i&&sc.a===sc.b?1:0],id=c.r+s,art=typeof CARD_ART==='object'&&CARD_ART;
  const style=`--bm:${Math.max(1,CW*k*.045).toFixed(2)}px;width:${(CW*k).toFixed(2)}px;height:${(CH*k).toFixed(2)}px;z-index:${c.z+1};transition-duration:${Math.round((pose.mid!=null?LIFT:MOVE)*x)}ms;transform:translate(${((c.x-box.x0-CW/2)*k).toFixed(2)}px,${((c.y-box.y0-CH/2)*k).toFixed(2)}px) rotate(${c.a}deg) rotateY(${c.up?0:180}deg)`;
  const face=art&&art[id]?`<img class="f" src="${artOf(id)}" alt="">`:`<b class="f${red?' r':''}">${c.r}${s}</b>`,back='<b class="b lat"></b>'; // the back is drawn in CSS, the same lattice as the hands' backs: the deck's SVG back fills its lattice with an SVG pattern, whose tiles are under a pixel at these sizes, and an iPhone drew it blank white (#109)
  return {attrs:{'data-r':c.r,'data-s':s,'data-up':c.up?1:0,'data-mid':pose.mid??'',style},inner:face+back}});
 return {key:sc.key+(red?'r':'b')+px+(room?'m':''),w:(room?Math.max(box.w,liftRight(sc)-box.x0):box.w)*k,cards}} // room: wide enough for the slides clear
function paintCards(e,v){const ks=e.querySelectorAll?.(':scope>.skb>.sk');
 if(e.dataset&&e.dataset.sk===v.key&&ks&&ks.length===2){v.cards.forEach((c,i)=>{for(const [a,x] of Object.entries(c.attrs))ks[i].setAttribute(a,x)});return}
 if(e.dataset)e.dataset.sk=v.key;
 e.innerHTML=`<span class="skb" style="width:${v.w.toFixed(2)}px">${v.cards.map(c=>`<span class="sk" ${Object.entries(c.attrs).map(([a,x])=>`${a}="${x}"`).join(' ')}>${c.inner}</span>`).join('')}</span>`}
const reducedMotion=()=>!!window.matchMedia?.('(prefers-reduced-motion: reduce)')?.matches;
let audioCtx=null;
function revealTick(sound){if(!sound)return;try{navigator.vibrate?.(8)}catch(e){}
 try{const A=window.AudioContext||window.webkitAudioContext;if(!A)return;audioCtx=audioCtx||new A();const o=audioCtx.createOscillator(),g=audioCtx.createGain();o.frequency.value=880;g.gain.value=.035;o.connect(g);g.connect(audioCtx.destination);const t=audioCtx.currentTime;g.gain.exponentialRampToValueAtTime(.0001,t+.08);o.start(t);o.stop(t+.09)}catch(e){}}
// One animator per place (the Play header, the Score tab). The number always changes at once; the cards follow, one
// point at a time: each move takes MOVE ms (plus LIFT ms to slide clear when a card changes layer), then holds HOLD
// ms so each score can be read, with a short lead-in and a hold at the end: about 1.5 s for 1 point, 4 s for 4. In Play the moves play
// large on a stage over the table (place.stage), clear of the tabs, Settings and Next hand, while the header's small
// cards step along; on the Score tab they play in place. Reduced motion: no stage and no sliding, a short hold per point.
const MOVE=480,LIFT=290,HOLD=220,LEAD=300,TAIL=450;
function pipAnimator(idOf,schemeFor,onDone,prefsOf=()=>S,place={}){ // prefsOf: this device's looks and sound (card colors, reveal sound)
 const shown=[null,null],run=[null,null],frames=[null,null],up=[false,false];let waiters=[],schemeKey,cur=[0,0]; // frames: what each team's moving cards show now
 const keyOf=()=>{const sc=schemeFor();return sc?sc.key:'none'};
 const PX=place.px||30,STAGE=place.stage,SPX=place.stagePx||150,moving=!!place.moving;
 const red=t=>teamRedWith(t,prefsOf().cardColors);
 const draw=(t,n,frame,running)=>{const e=$(idOf(t));if(!e)return;const sc=schemeFor();e.hidden=!sc;if(!sc){e.innerHTML='';if(e.dataset)e.dataset.sk='';return}
  const anim=!!running&&!reducedMotion();e.classList?.toggle?.('run',!!running);e.classList?.toggle?.('anim',anim&&moving);
  paintCards(e,scoreCards(sc,moving&&frame||scorePose(sc,n),red(t),PX,moving,speedOf(prefsOf())))};
 const stage=(t,frame,on)=>{if(!STAGE)return;const e=$(STAGE+t);if(!e)return;const sc=schemeFor();
  if(!on||!sc||reducedMotion()||(place.stageOk&&!place.stageOk())){up[t]=false;e.classList?.toggle?.('on',false);return} // only over a finished hand: never over the next deal's cards
  up[t]=true;e.classList?.toggle?.('on',true);const l=e.querySelector?.('small');if(l)l.textContent=$(t?'themL':'usL')?.textContent||(t?'Them':'Us');
  paintCards(e.querySelector?.('.stc')||e,scoreCards(sc,frame,red(t),SPX,true,speedOf(prefsOf())))};
 const busy=()=>!!(run[0]||run[1]);
 const release=()=>{if(!busy()){const w=waiters;waiters=[];w.forEach(f=>f())}};
 const cancel=t=>{if(run[t]){run[t].dead=true;run[t]=null;stage(t,null,false)}}; // a cancelled animation's callbacks do nothing (no moves, no tick)
 function animate(t,from,to){const tok={dead:false,to};run[t]=tok;const sc=schemeFor();let k=from,q=[];
  frames[t]=scorePose(sc,from);draw(t,from,null,true);stage(t,frames[t],true);
  const step=()=>{if(tok.dead)return;const rm=reducedMotion(),x=speedOf(prefsOf());
   if(q.length){const f=q.shift();frames[t]=f;if(!q.length){k++;shown[t]=k;draw(t,k,f,true);revealTick(prefsOf().revealSound)}else draw(t,k,f,true);stage(t,f,true);setTimeout(step,Math.round((rm?HOLD:q.length?LIFT:MOVE+HOLD)*x));return}
   if(k<Math.min(tok.to,sc.cap)){q=scoreFrames(sc,k,k+1);if(rm)q=q.slice(-1);return step()}
   if(!tok.ended&&!rm){tok.ended=true;setTimeout(step,Math.round(TAIL*x));return}
   run[t]=null;stage(t,null,false);draw(t,k,null,false);sync(cur);release();if(!busy()&&onDone)onDone()};
  setTimeout(step,Math.round((reducedMotion()?60:LEAD)*speedOf(prefsOf())))}
 function sync(sc){if(place.stageOk&&!place.stageOk())for(const t of [0,1])stage(t,null,false); // the hand moved on: the reveal finishes in the header
  const s=schemeFor(),cap=s?s.cap:Infinity;cur=sc.map(x=>Math.min(x,cap)); // past the cards' most there's nothing more to show, so no steps or ticks
  const pk=keyOf();
  if(pk!==schemeKey){const was=busy();schemeKey=pk;for(const t of [0,1]){cancel(t);shown[t]=cur[t];draw(t,cur[t])}release();if(was&&onDone)onDone();return} // new cards or Numbers only: at once, and a cut-short reveal counts as finished
  for(const t of [0,1]){const to=cur[t];
   if(run[t]){if(to<run[t].to){cancel(t);shown[t]=to;draw(t,to)}else run[t].to=to;continue} // a decrease mid-reveal shows at once; a further gain carries on
   if(shown[t]==null||to<shown[t]||!s){shown[t]=to;draw(t,to)}else if(to>shown[t])animate(t,shown[t],to);else draw(t,to)}
  release()}
 // pending(sc): would these scores still be moving? (so a win message can wait for the last point)
 const pending=sc=>{const s=schemeFor();if(!s)return false;if(keyOf()!==schemeKey)return false; // new cards or Numbers only show at once
  return busy()||[0,1].some(t=>shown[t]!=null&&Math.min(sc[t],s.cap)>shown[t])};
 return {sync,pending,redraw:()=>{for(const t of [0,1]){const f=run[t]?frames[t]:null;draw(t,shown[t]??0,f,!!run[t]);if(run[t]&&up[t])stage(t,f,true)}},hideStage:()=>{for(const t of [0,1])stage(t,null,false)}, /* a looks change repaints what shows now, mid-move included, with no move or tick */done:()=>busy()?new Promise(r=>waiters.push(r)):Promise.resolve(),shown,
  reset:()=>{cancel(0);cancel(1);shown[0]=shown[1]=null;release()}}}
let pipTarget=10,pipPrefs=null,pipStage=false; // set by drawHeader: the table's target and this device's looks and sound
const headPips=pipAnimator(t=>'pc'+t,()=>schemeOf(pipTarget,(pipPrefs||S).cardPair),undefined,()=>pipPrefs||S,{px:30,stage:'pst',stagePx:120,stageOk:()=>pipStage}); // pipStage: the hand on the table is over
const revealDone=()=>headPips.done(); // the game-over message waits for the last reveal; "Next hand" never does
function wait(ms){const g=gen;return new Promise((res,rej)=>setTimeout(()=>g===gen?res():rej('x'),ms))}
// Pacing (#54 part 3): the pauses that let people follow the table belong to the device, not to the rules. The game
// names each beat and the pacer decides how long it lasts. On this device that is the usual pause, the same lengths as
// before, and at game over the scoring cards' reveal. A server, or a test, can run with no pauses and the game plays
// the same. A beat decides nothing: it makes no random draws and reads no clock, and a new game cancels it like any wait.
// Pauses that wait for a person (table talk's "Start bidding", Next hand) are questions, not beats.
const BEATS={think:500,thinkPlay:450,dealt:900,saidHuman:200,said:450,turnedDown:1000,redeal:1500,trump:1300,trick:1300,reveal:null};
// Game speed (#80): this device's choice of how long each beat lasts, as a multiple of the usual pause. Normal is the
// usual pace, exactly as before. It shortens or lengthens pauses only: never a person's turn (that waits for them, and a
// deadline for a seat on another device is the table's), never a random draw, a legal move or a result. A change takes
// effect from the next beat. Reduced motion is about movement, not pauses, so it doesn't change these.
const SPEEDS={relaxed:1.5,normal:1,fast:0.5,fastest:0.15};
const isSpeed=v=>typeof v==='string'&&Object.prototype.hasOwnProperty.call(SPEEDS,v); // own keys only: not 'constructor' or '__proto__'
const speedOf=prefs=>isSpeed(prefs&&prefs.speed)?SPEEDS[prefs.speed]:1; // anything unknown or unset is Normal
const devicePacer=(beat,ms)=>beat==='reveal'?revealDone():wait(Math.round(ms*speedOf(S)));
const noPauses=()=>{const g=gen;return Promise.resolve().then(()=>{if(g!==gen)throw 'x'})}; // a server's pace: at once
let pacer=devicePacer;
function pace(beat){if(!Object.prototype.hasOwnProperty.call(BEATS,beat))throw new Error('no beat '+beat);if(replaying())return gate();return pacer(beat,BEATS[beat]).then(gate)} // a beat that ends while paused waits at the gate
function ask(msg,btns,aloneOpt,noHint){H.msg=msg;act={btns,aloneOpt:aloneOpt&&S.alone,al:false,noHint:!!noHint};render();return new Promise((res,rej)=>{act.res=res;pend=rej})}
function humanPick(ids){return new Promise((res,rej)=>{pick={ids:new Set(ids),res};pend=rej;render()})}

/* ---------- simple policy, used to play out simulated deals ---------- */
const win=g=>g.trick.reduce((a,b)=>pow(b.c,g.trump,g.led)>pow(a.c,g.trump,g.led)?b:a);
const nxtG=(g,p)=>{let q=(p+1)%4;while(q===g.sit||q===g.dsit)q=(q+1)%4;return q};
const trickN=g=>4-(g.sit>=0)-(g.dsit>=0); // cards in a trick: one fewer for each seat sitting out (a loner's partner, a lone defender's partner)
const firstLead=(g,d)=>g.dsit>=0?(g.dsit+2)%4:nxtG(g,d); // a lone defender leads (#36)
function heur(g,p){
 const t=g.trump,L=[...legal(g.hands[p],g.led,t)].sort((a,b)=>val(a,t)-val(b,t));
 if(L.length===1)return L[0];
 if(!g.trick.length){
  const tr=L.filter(c=>eff(c,t)===t);
  if(team(p)===team(g.maker)&&tr.length&&(p===g.maker||tr.length>=2||tr.at(-1).r==='J'))return tr.at(-1);
  const off=L.filter(c=>eff(c,t)!==t),aces=off.filter(c=>c.r==='A');
  return aces[0]||off[0]||L[0]}
 const w=win(g),wp=pow(w.c,t,g.led),n=trickN(g),last=g.trick.length===n-1;
 if(team(w.p)===team(p)&&(last||wp>=50||w.c.r==='A'))return L[0];
 const beat=L.filter(c=>pow(c,t,g.led)>wp);
 return beat[0]||L[0]}
function playout(g,p,first){
 const n=trickN(g);
 for(;;){
  while(g.trick.length<n){const c=first||heur(g,p);first=null;const h=g.hands[p];h.splice(h.indexOf(c),1);g.trick.push({p,c});if(!g.led)g.led=eff(c,g.trump);p=nxtG(g,p)}
  const w=win(g).p;g.tricks[team(w)]++;g.trick=[];g.led=null;p=w;
  if(!g.hands[w].length)return g}}
function util(g,tm){const mt=team(g.maker),mk=g.tricks[mt],v=mk>=3?(mk===5?(g.alone?4:2):1):g.dsit>=0?-4:-2;return tm===mt?v:-v}

/* ---------- hidden-card sampling: only what player p could know ---------- */
function sample(p,state=H,dealer=S.dealer){
 const d=dealer,t=state.trump,own=new Set(state.hands[p].map(c=>c.id));
 const forced=state.picked&&p!==d&&!state.played.has(state.picked.id)?state.picked:null;
 const pool0=ALL.filter(c=>!own.has(c.id)&&!state.played.has(c.id)&&c.id!==state.downCard?.id&&c.id!==forced?.id&&!(p===d&&c.id===state.discard?.id)&&!(outOf(state,p)||[]).some(x=>x.id===c.id));
 const others=[0,1,2,3].filter(q=>q!==p&&q!==state.sit&&q!==state.dsit).sort((a,b)=>state.void[b].size-state.void[a].size);
 for(let tr=0;tr<40;tr++){
  const pool=shuffle([...pool0]),hands=[[],[],[],[]];hands[p]=[...state.hands[p]];
  if(forced)hands[d].push(forced);
  let ok=true;
  for(const q of others){
   while(hands[q].length<state.hands[q].length){
    const i=tr<39?pool.findIndex(c=>!state.void[q].has(eff(c,t))):0;
    if(i<0){ok=false;break}hands[q].push(pool.splice(i,1)[0])}
   if(!ok)break}
  if(ok)return hands}}
// Before the first lead against a loner (no card played yet), from seat p's view: the maker's hand is drawn first,
// among up to 200 random hands of the hidden cards the first with a talkStrength of QUICK_ALONE or more in trump (else
// the strongest drawn), then the rest go to the other seats still playing. Its partner gets none.
function sampleLoner(p,state,dealer){
 const d=dealer,t=state.trump,m=state.maker,own=new Set(state.hands[p].map(c=>c.id));
 const forced=state.picked&&p!==d?state.picked:null;
 const pool=ALL.filter(c=>!own.has(c.id)&&c.id!==state.downCard?.id&&c.id!==forced?.id&&!(p===d&&c.id===state.discard?.id)&&!(outOf(state,p)||[]).some(x=>x.id===c.id));
 const fm=forced&&m===d?[forced]:[],need=state.hands[m].length-fm.length;let best=null,bs=-1;
 for(let k=0;k<200;k++){const ix=new Set();while(ix.size<need)ix.add(Math.random()*pool.length|0);const h=[...fm,...[...ix].map(i=>pool[i])],v=talkStrength(h,t);if(v>bs){bs=v;best=h}if(v>=QUICK_ALONE)break}
 const rest=shuffle(pool.filter(c=>!best.includes(c))),hands=[[],[],[],[]];hands[p]=[...state.hands[p]];hands[m]=best;
 if(forced&&m!==d)hands[d].push(forced);
 for(const q of [0,1,2,3])if(q!==p&&q!==m&&q!==state.sit&&q!==state.dsit)while(hands[q].length<state.hands[q].length)hands[q].push(rest.pop());
 return hands}
// need (#77 part 2): when given, each result is scored by the win chance after it (winAfter) instead of its points.
function decidePlay(p,N=NPLAY,state=H,dealer=S.dealer,need=null){
 const L=legal(state.hands[p],state.led,state.trump);
 if(L.length===1)return {c:L[0],opts:[{c:L[0],ev:null}],N:0};
 const sum=L.map(()=>0),per=L.map(()=>[]); // per: each deal's value, for the uncertainty of each gap (#81)
 for(let i=0;i<N;i++){
  const hs=sample(p,state,dealer);
  L.forEach((c,k)=>{const g={hands:hs.map(h=>[...h]),trump:state.trump,maker:state.maker,alone:state.alone,sit:state.sit,dsit:state.dsit,tricks:[...state.tricks],trick:[...state.trick],led:state.led};const u=util(playout(g,p,c),team(p)),x=need?winAfter(u,need):u;sum[k]+=x;per[k].push(x)})}
 // by points, a lower card wins near-ties (1e-4 per rank step); by win chance (#100 review), the higher chance always wins and the lower card only breaks an exact tie
 const opts=L.map((c,k)=>({c,ev:sum[k]/N,k:sum[k]/N-val(c,state.trump)*1e-4,i:k})).sort(need?(a,b)=>b.ev-a.ev||val(a.c,state.trump)-val(b.c,state.trump):(a,b)=>b.k-a.k);
 for(const o of opts)o.se=pairSE(per[opts[0].i],per[o.i]); // each option's gap from the best, on the same deals
 return {c:opts[0].c,opts,N,need}}
// The dealer's discard (#81), judged like a card play: each of its six cards put down in turn over the same N deals of
// the cards it can't see (common deals, so the differences are fair), each played out from the first lead. Only what
// the dealer can see: its own six cards; the others' hands are dealt from the rest. Hint and grading use it; the
// computer players still discard by discardChoice's rule.
// With No ace, no face, no trump on (#34), a discard that leaves five 9s and 10s and no trump lets the dealer call a
// misdeal before the first lead, which is worth 0 (the same dealer deals again): that card is worth the better of
// playing on and the misdeal (#99 review). The misdeal call itself is judged on its own afterwards.
// need (#77): near the end of a game, each result is scored by the win chance after it, and a misdeal by the chance now.
function discardEval(p,N=NPLAY,state=H,dealer=S.dealer,settings=state.record?state.record.settings:S,need=null){
 const h=state.hands[p],sum=h.map(()=>0),per=h.map(()=>[]),mis=h.map(c=>!!settings.noTrump&&isNoTrump(h.filter(x=>x!==c),state.trump)),zero=need?winChance(need[0],need[1]):0;
 for(let i=0;i<N;i++){
  const hs=sample(p,state,dealer);
  h.forEach((c,k)=>{const hands=hs.map(x=>[...x]);hands[p]=hands[p].filter(x=>x!==c);const g={hands,trump:state.trump,maker:state.maker,alone:state.alone,sit:state.sit,dsit:state.dsit,tricks:[0,0],trick:[],led:null},u0=util(playout(g,nxtG(g,dealer)),team(p)),u=need?winAfter(u0,need):u0;sum[k]+=u;per[k].push(u)})}
 const opts=h.map((c,k)=>{const play=sum[k]/N,m=mis[k]&&play<zero,ev=m?zero:play;return {c,ev,play,mis:m,k:ev-val(c,state.trump)*1e-4,i:k}}).sort(need?(a,b)=>b.ev-a.ev||val(a.c,state.trump)-val(b.c,state.trump):(a,b)=>b.k-a.k); // ties: put down the lower card (by win chance, only an exact tie, as decidePlay)
 const vals=o=>o.mis?per[o.i].map(()=>zero):per[o.i]; // a card counted as the misdeal's value is worth that on every deal
 for(const o of opts)o.se=pairSE(vals(opts[0]),vals(o));
 // Against a loner (or as its maker) with Defend alone on and no lone defender yet, the deals assume a partnered defense.
 const lone=!!(state.alone&&settings.defendAlone&&!(state.dsit>=0));
 return {c:opts[0].c,opts,N,lone,need}}
const misTxt=d=>!d.opts.some(o=>o.mis)?'':d.need?` Putting down ${andList(d.opts.filter(o=>o.mis).map(o=>cs(o.c)))} leaves five 9s and 10s and no trump, so you could then call a misdeal (the same dealer deals again, so your chance to win stays ${winPct(winChance(d.need[0],d.need[1]))}); ${d.opts.filter(o=>o.mis).length>1?'those count':'that counts'} at that chance rather than ${andList(d.opts.filter(o=>o.mis).map(o=>winPct(o.play)))} for playing on.`:` Putting down ${andList(d.opts.filter(o=>o.mis).map(o=>cs(o.c)))} leaves five 9s and 10s and no trump, so you could then call a misdeal (worth 0, the same dealer deals again); ${d.opts.filter(o=>o.mis).length>1?'those count':'that counts'} as 0 rather than ${andList(d.opts.filter(o=>o.mis).map(o=>fmt(o.play)))} for playing on.`;
const loneDiscTxt=d=>d.lone?' With Defend alone on, these deals assume the defenders play together against the loner; a lone defender, who leads and scores 4 for a euchre, is not in them.':'';
// ex: cards this seat knows are out of play (the three it put face down in a farmer's swap)
// out (an optional 11th argument, #82; the signature line stays as tests hook it): filled with how the same N deals came
// out for the caller's team: n=[euchred, 3 or 4 tricks, all five] and N. It only counts what the average already uses,
// so it adds no random draws and changes no decision.
function simBidX(hand,p,d,up,t,alone,round,N,pointsNeeded=Infinity,ex=null){
 const out=arguments.length>10?arguments[10]:null,per=[],own=new Set([...hand,...(ex||[])].map(c=>c.id));
 const pool0=ALL.filter(c=>!own.has(c.id)&&c.id!==up.id),sit=alone?(p+2)%4:-1;let sum=0;const n=[0,0,0];
 for(let i=0;i<N;i++){
  const pool=shuffle([...pool0]),hands=[0,1,2,3].map(q=>q===p?[...hand]:pool.splice(0,5));
  if(round===1&&sit!==d){hands[d].push(up);const x=discardChoice(hands[d],t);hands[d].splice(hands[d].indexOf(x),1)}
  if(sit>=0)hands[sit]=[];
  const g={hands,trump:t,maker:p,alone,sit,tricks:[0,0],trick:[],led:null};
  const v=util(playout(g,nxtG(g,d)),team(p));n[v<0?0:v===1?1:2]++;sum+=Math.min(pointsNeeded,v);per.push(Math.min(pointsNeeded,v))}
 if(out){out.n=n;out.N=N;out.alone=alone;out.cap=pointsNeeded;out.v=per} // per: each deal's value (#81)
 return sum/N}
// What a hand is worth to its holder's team if it is played out instead of redealt (#33), from what seat p can see: its
// own five cards and the up card. The other hands and the kitty are dealt at random from the rest; everyone bids by a
// quick strength rule (quickBid), the dealer picks up and discards, and the cards are played out by the simple policy.
// A redeal is worth 0, so a call pays when this is below 0.
// quickBid: call at a talkStrength of QUICK_CALL or more, partnered; with stick the dealer, a stuck dealer names its best
// suit. It keeps to the table's rules: under Canadian loner the dealer's partner may order up in round one only alone,
// so it does that only with going alone on and a hand of QUICK_ALONE or more (then the dealer sits out), else it passes.
const QUICK_CALL=6.5,QUICK_ALONE=9;
function quickBid(hands,up,d,st){
 for(let i=1;i<=4;i++){const q=(d+i)%4,x=talkStrength(q===d?[...hands[q],up]:hands[q],up.s),o=legalBids1(q,{...st,dealer:d});
  if(canadianSeat(q,{...st,dealer:d})){if(o.includes('up-alone')&&x>=QUICK_ALONE)return {t:up.s,maker:q,r:1,alone:true};continue}
  if(x>=QUICK_CALL)return {t:up.s,maker:q,r:1,alone:false}}
 for(let i=1;i<=4;i++){const q=(d+i)%4,b=round2Suits(up).map(s=>[s,talkStrength(hands[q],s)]).sort((a,b)=>b[1]-a[1])[0];if(b[1]>=QUICK_CALL||st.stick&&q===d)return {t:b[0],maker:q,r:2,alone:false}}
 return null}
// keep: with a farmer's swap (#32), the two cards kept; the three from the kitty are the cards left after the deal.
function simDeal(hand,p,d,N,st,up,keep=null,need=null,out=null){ // out: each deal's value, for its uncertainty
 const own=new Set([...hand,up].map(c=>c.id)),pool0=ALL.filter(c=>!own.has(c.id)),zero=need?winChance(need[0],need[1]):0;let sum=0;
 for(let i=0;i<N;i++){
  const pool=shuffle([...pool0]),hands=[0,1,2,3].map(q=>q===p?[...hand]:pool.splice(0,5));
  if(keep)hands[p]=[...keep,...pool.slice(0,3)];
  const b=quickBid(hands,up,d,st);
  if(!b){sum+=zero;if(out)out.push(zero);continue} // passed out: redealt, worth 0 (by win chance, the chance now)
  const sit=b.alone?(b.maker+2)%4:-1;
  if(b.r===1&&sit!==d){hands[d].push(up);const x=discardChoice(hands[d],b.t);hands[d].splice(hands[d].indexOf(x),1)}
  if(sit>=0)hands[sit]=[];
  const g={hands,trump:b.t,maker:b.maker,alone:b.alone,sit,tricks:[0,0],trick:[],led:null};
  const u=util(playout(g,nxtG(g,d)),team(p)),w=need?winAfter(u,need):u;sum+=w;if(out)out.push(w)}
 return sum/N}
// The two cards a farmer's swap keeps: the two highest (10s before 9s), a pair of one suit if that's a tie.
function farmerKeep(h){const k=[...h].sort((a,b)=>RV[b.r]-RV[a.r]||SUITS.indexOf(a.s)-SUITS.indexOf(b.s));const top=k.filter(c=>c.r===k[1].r);
 if(k[0].r===k[1].r){for(const a of top)for(const b of top)if(a!==b&&a.s===b.s)return [a,b]}return k.slice(0,2)}
// The coach's farmer's swap (#81): every pair of the five cards kept, each over the same N deals of the cards seat p
// can't see (common deals, sameDeals with one key per swap, so the differences are fair and none of the game's random
// numbers are drawn), the kitty's three dealt from them, then bid by the quick rule and played out (simDeal). Best
// first. need (#77): by the chance to win the game near the end. Computer players still keep their two highest
// (farmerKeep); the coach goes by the averages, which differ from that rule in most hands, by 0.1 points or more in
// about a third (build notes). The value of swapping at all (declareChoice) still assumes the computer players' pair.
function swapEval(hand,p,settings,up,N,key,need=null){
 const h=[...hand].sort((a,b)=>a.id<b.id?-1:1),st={dealer:settings.dealer,stick:!!settings.stick,alone:!!settings.alone,canadian:!!settings.canadian},rule=farmerKeep(h).map(c=>c.id),opts=[];
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const keep=[h[i],h[j]],per=[],ev=sameDeals(key,()=>simDeal(h,p,settings.dealer,N,st,up,keep,need,per));opts.push({keep:keep.map(c=>c.id),ev,v:asPts(ev,need),rule:keep.every(c=>rule.includes(c.id)),per})}
 opts.sort((a,b)=>b.ev-a.ev||(b.rule?1:0)-(a.rule?1:0));
 for(const o of opts)o.se=asPts(pairSE(opts[0].per,o.per),need); /* each pair's gap from the best, on the same deals (#81, as #157) */
 for(const o of opts)delete o.per;return {opts,N,need,rule}}
// Whether to make a house-rule call before bidding: a redeal (worth 0) or a farmer's swap (its simulated value) against
// playing the hand out; the best of them, playing on when it ties. settings: the hand's table rules and its dealer; up:
// the up card everyone can see; swapped: someone has already swapped this hand.
// post: after trump is named (#34), the state seat p sees (trump, maker, who sits out); computer players call a misdeal
// only on defense (David, Dec 28), and the simulated value of playing on is shown alongside.
// need (#77): near the end of a game, each choice by the chance to win the game it leads to; a redeal or misdeal keeps
// the chance now. ev, evSwap and the misdeal's value are then chances to win; vals are those chances as points at this
// score (asPts), so a miss is still measured in points.
function declareChoice(hand,p,settings,c,up,swapped=false,post=null,need=null){const calls=declareCalls(hand,settings,swapped,post&&post.trump);if(!calls.length)return {v:'play',calls,ev:null};
 const zero=need?winChance(need[0],need[1]):0,P=x=>asPts(x,need);
 // After trump, computer players follow a fixed policy (David, Dec 28): call it on defense, play on as makers. The
 // coach for a person goes by the averages instead (coach), so it never calls a clearly worse choice right or close.
 // ses: each option's gap from the coach's choice, one standard error from the simulated deals (#81); a fixed value
 // (a misdeal, a redeal) has none of its own, and playing on and swapping are simulated on separate deals.
 if(post){const per=[],ev=simPlayOn(p,post,settings.dealer,c.n,null,need,per),def=team(p)!==team(post.maker),v=def?calls[0]:'play',vals={play:P(ev),[calls[0]]:P(zero)},o=v==='play'?calls[0]:'play',coach=vals[o]>vals[v]?o:v,e=P(meanSE(per));
  return {v,coach,calls,ev,zero,vals,ses:{play:coach==='play'?0:e,[calls[0]]:coach==='play'?e:0},N:c.n,post:true,def,need}}
 const st={dealer:settings.dealer,stick:!!settings.stick,alone:!!settings.alone,canadian:!!settings.canadian};
 const perP=[],perS=[],ev=simDeal(hand,p,settings.dealer,c.bn,st,up,null,need,perP),vals={play:P(ev)};let v='play',best=vals.play;
 const keep=calls.includes('farmer-swap')?farmerKeep(hand):null,evSwap=keep?simDeal(hand,p,settings.dealer,c.bn,st,up,keep,need,perS):null;
 for(const x of calls){vals[x]=P(x==='farmer-swap'?evSwap:zero);if(vals[x]>best){best=vals[x];v=x}}
 const own={play:meanSE(perP),'farmer-swap':perS.length?meanSE(perS):0},ses={};for(const k in vals)ses[k]=k===v?0:P(Math.hypot(own[v]||0,own[k]||0));
 return {v,coach:v,calls,ev,evSwap,zero,keep:keep&&keep.map(c=>c.id),vals,ses,N:c.bn,need}}
// The value of playing a hand on from the first lead, from seat p's view: hidden cards dealt as sample() does, played out.
// draw: another way to lay out the hidden cards (default sample).
function simPlayOn(p,state,dealer,N,draw=null,need=null,out=null){let sum=0;const lead=firstLead(state,dealer);
 for(let i=0;i<N;i++){const hs=draw?draw():sample(p,state,dealer),g={hands:hs.map(h=>[...h]),trump:state.trump,maker:state.maker,alone:state.alone,sit:state.sit,dsit:state.dsit,tricks:[0,0],trick:[],led:null},u=util(playout(g,lead),team(p)),w=need?winAfter(u,need):u;sum+=w;if(out)out.push(w)}
 return sum/N}
// Claim the rest (#70): on its lead, a player whose cards are sure to win every remaining trick may lay them down.
// "Sure" from its own view alone: the cards it can't see (not in its hand, not played, not known out of play) could
// lie anywhere, except that a seat that showed out of a suit has none. Safe, not exhaustive: it may refuse a claim
// that would in fact win, never grant one that could lose. Its trumps must all be higher than every unseen trump; if
// it also holds other suits, it must hold enough trumps to draw every trump one seat could still have; and in each
// other suit its cards must all be higher than every unseen card of that suit. It then leads trumps from the top,
// then each other suit from the top (claimOrder). Partners count as opponents here.
function canClaimV(V){
 if(!V.settings||!V.settings.claim||V.phase!=='play'||V.turn!==V.seat||V.trick.length||!V.trump)return false;
 const p=V.seat,t=V.trump,hand=V.hand.map(byId);if(!hand.length)return false;
 const known=new Set([...V.hand,...V.played,...(V.downCard?[V.downCard]:[]),...(V.discard?[V.discard]:[]),...(V.under||[])]);
 const out=ALL.filter(c=>!known.has(c.id)),P=c=>pow(c,t,eff(c,t));
 const others=[0,1,2,3].filter(q=>q!==p&&q!==V.sit&&q!==V.dsit&&V.counts[q]>0);
 const myT=hand.filter(c=>eff(c,t)===t),outT=out.filter(c=>eff(c,t)===t);
 if(myT.length&&outT.length&&Math.min(...myT.map(P))<Math.max(...outT.map(P)))return false;
 const holders=others.filter(q=>!V.voids[q].includes(t)),maxT=holders.length?Math.min(outT.length,Math.max(...holders.map(q=>V.counts[q]))):0;
 if(myT.length<hand.length&&myT.length<maxT)return false;
 for(const s of SUITS){if(s===t)continue;const mine=hand.filter(c=>eff(c,t)===s),o=out.filter(c=>eff(c,t)===s);if(mine.length&&o.length&&Math.min(...mine.map(P))<Math.max(...o.map(P)))return false}
 return true}
const claimOrder=(hand,t)=>{const T=hand.filter(c=>eff(c,t)===t).sort((a,b)=>pow(b,t,t)-pow(a,t,t)),O=hand.filter(c=>eff(c,t)!==t).sort((a,b)=>eff(a,t).localeCompare(eff(b,t))||pow(b,t,eff(b,t))-pow(a,t,eff(a,t)));return [...T,...O]};
// During a claim nobody decides: the claimer plays down its order; everyone else plays its lowest legal card.
function claimMove(p){const L=legal(H.hands[p],H.led,H.trump);if(p===H.claim.p)return claimOrder(H.hands[p],H.trump).find(x=>L.includes(x));return [...L].sort((a,b)=>val(a,H.trump)-val(b,H.trump))[0]}
// Defend alone (#36): against a loner, a defender may play without its partner. Seat p compares playing on with its
// partner and playing alone (leading, and worth 4 on a euchre), from the first lead, over layouts of the cards it can't see.
// A maker who went alone showed a strong hand, so the layouts give it one (a talkStrength of QUICK_ALONE or more in trump,
// as the quick bidding rule needs to go alone); without that, a loner looks far weaker than it is and defending alone
// looks too good.
// Both options are played out on the same layouts, so a close call isn't decided by sampling noise (PR #94 review).
// need (#77): near the end of a game, by the chance to win the game; ev and ea are then chances, vals those as points.
function defendChoice(p,state,dealer,c,need=null){const N=c.bn,lay=Array.from({length:N},()=>sampleLoner(p,state,dealer)),from=()=>{let i=0;return ()=>lay[i++]};
 const pn=[],pa=[],no=simPlayOn(p,{...state,dsit:-1},dealer,N,from(),need,pn),alone=simPlayOn(p,{...state,dsit:(p+2)%4},dealer,N,from(),need,pa),v=alone>no?'alone':'no',e=asPts(pairSE(pn,pa),need); // the same layouts both ways
 return {v,vals:{no:asPts(no,need),alone:asPts(alone,need)},ses:{no:v==='no'?0:e,alone:v==='alone'?0:e},ev:no,ea:alone,N,need}}
const defendNums=d=>d.need?`Over ${d.N} layouts of the hidden cards, defending with its partner gives its team about ${winPct(d.ev)} chance to win the game, and alone ${winPct(d.ea)} (a lone defender leads, and a euchre scores 4).`:`Over ${d.N} layouts of the hidden cards, defending with its partner averaged ${fmt(d.ev)} points for its team, and alone ${fmt(d.ea)} (a lone defender leads, and a euchre scores 4).`;
// you: the person's coach, which goes by the averages; a computer player follows its policy (declareChoice)
// near the end (need), the same figures as chances to win the game (#77)
const declareWin=(d,you)=>{const tm=you?'your':'its';return d.post?`Playing it out gives ${tm} team about ${winPct(d.ev)} chance to win the game, over ${d.N} layouts of the hidden cards; a misdeal keeps it at ${winPct(d.zero)}. ${you?(d.coach!==d.v?`Computer players ${d.def?'on defense call it':'on the making side play on'}, but here ${d.coach==='play'?'playing it':'a misdeal'} gives the better chance.`:''):d.def?'On defense, it takes the hand away from the makers.':'Its team made trump, so it plays on.'}`:`Playing it out gives ${tm} team about ${winPct(d.ev)} chance to win the game, over ${d.N} simulated deals; ${d.evSwap!=null?`swapping three cards with the kitty (keeping the two highest, ${d.keep.map(id=>cs(byId(id))).join(' ')}, as the computer players do; once you swap, Hint weighs every pair you could keep) gives ${winPct(d.evSwap)}.`:`a redeal keeps it at ${winPct(d.zero)}.`}`};
const declareNums=(d,you=false)=>d.need?declareWin(d,you):d.post?`Playing it out averaged ${fmt(d.ev)} points for ${you?'your':'its'} team over ${d.N} layouts of the hidden cards; a misdeal is worth 0. ${you?(d.coach!==d.v?`Computer players ${d.def?'on defense call it':'on the making side play on'}, but here ${d.coach==='play'?'playing it':'a misdeal'} is worth more.`:''):d.def?'On defense, it takes the hand away from the makers.':'Its team made trump, so it plays on.'}`:`Playing it out averaged ${fmt(d.ev)} points for its team over ${d.N} simulated deals; ${d.evSwap!=null?`swapping three cards with the kitty (keeping the two highest, ${d.keep.map(id=>cs(byId(id))).join(' ')}, as the computer players do; once you swap, Hint weighs every pair you could keep) averaged ${fmt(d.evSwap)}.`:'a redeal is worth 0.'}`;
function canAlone(h,t,enabled=S.alone){
 const tr=h.filter(c=>eff(c,t)===t),has=(r,s)=>tr.some(c=>c.r===r&&c.s===s);
 return enabled&&tr.length>=3&&(has('J',t)||(has('J',mate(t))&&has('A',t)))}
function discardChoice(h,t){
 const off=h.filter(c=>eff(c,t)!==t);
 if(!off.length)return h.reduce((a,b)=>val(a,t)<=val(b,t)?a:b);
 const k=c=>RV[c.r]-(off.filter(x=>x.s===c.s).length===1&&c.r!=='A'?2:0);
 return off.reduce((a,b)=>k(a)<=k(b)?a:b)}
function discardWhy(h,x,t){
 const off=h.filter(c=>eff(c,t)!==t);
 if(!off.length)return `All trump, so it let go of its lowest trump, ${cs(x)}.`;
 return off.filter(c=>c.s===x.s).length===1&&x.r!=='A'?`Discarded ${cs(x)} to void ${x.s}, so it can trump that suit later.`:`Discarded ${cs(x)}, its weakest off-suit card.`}

/* ---------- match-aware bidding (#77) ---------- */
// The objective: the chance that this seat's team wins the game, not the points of this one hand. winChance(a,b) is the
// chance that a team needing a more points wins against one needing b, if every hand from here is an average hand:
// per hand, each team scores 1 point 32.8% of the time, 2 points 13.1% (marches and euchres), 4 points 3.7% (loner
// marches), approximately, from Hard against Hard in the #71 check (which counted completed hands only, with stick the dealer on);
// the rates are normalized, so the 0.8% they leave over is ignored. Who deals next is left out.
const HAND_PTS=[[1,.328],[2,.131],[4,.037]];
const winMemo=new Map();
function winChance(a,b){if(a<=0)return 1;if(b<=0)return 0;const k=a*64+b;if(winMemo.has(k))return winMemo.get(k);
 let w=0,q=0;for(const [n,f] of HAND_PTS){w+=f*(winChance(a-n,b)+winChance(a,b-n));q+=2*f}
 const v=w/q;winMemo.set(k,v);return v} // a redeal changes nothing, so it drops out
// What a hand's result is worth to team tm when it needs need[0] and the other team need[1]: the win chance after it.
const winAfter=(u,need)=>winChance(need[0]-Math.max(u,0),need[1]-Math.max(-u,0));
// Like simBidX, but each simulated result is scored by the win chance after it.
function simBidW(hand,p,d,up,t,alone,round,N,ex,need){
 const own=new Set([...hand,...(ex||[])].map(c=>c.id)),pool0=ALL.filter(c=>!own.has(c.id)&&c.id!==up.id),sit=alone?(p+2)%4:-1;let sum=0;
 for(let i=0;i<N;i++){
  const pool=shuffle([...pool0]),hands=[0,1,2,3].map(q=>q===p?[...hand]:pool.splice(0,5));
  if(round===1&&sit!==d){hands[d].push(up);const x=discardChoice(hands[d],t);hands[d].splice(hands[d].indexOf(x),1)}
  if(sit>=0)hands[sit]=[];
  const g={hands,trump:t,maker:p,alone,sit,tricks:[0,0],trick:[],led:null};
  sum+=winAfter(util(playout(g,nxtG(g,d)),team(p)),need)}
 return sum/N}
// Score-aware bids for a computer player: call and alone by the win chance each leads to, against a pass priced as
// above. settings.need is [points this team needs, points the other needs], from the score everyone can see.
// A pass is priced as the points rule prices it, at the calling cutoff TH, turned into win chance: the chance now plus
// TH times what one point is worth at this score (pointWorth). This is an approximation, not a simulated pass; a
// simulated pass (the other seats bidding by the quick strength rule) was tried and did no better than the points rule
// (49.6% of 2,000 games), while this won 51.6% of 6,000 (build notes, #77). The alone margin is priced the same way.
// Going alone only pays in its extra points; when a march of 2 already wins the game, alone only adds risk.
const aloneWorth=need=>winAfter(4,need)>winAfter(2,need)+1e-12;
const pointWorth=need=>(winAfter(1,need)-winAfter(-1,need))/2;
const passWin=need=>winChance(need[0],need[1])+TH*pointWorth(need);
function matchBid1(p,state,settings,c){
 const t=state.up.s,h=p===settings.dealer?[...state.hands[p],state.up]:state.hands[p],ex=outOf(state,p),need=settings.need,d=settings.dealer;
 const cn=canadianSeat(p,settings),pw=passWin(need),m=.1*pointWorth(need);
 if(cn&&!settings.alone)return {call:false,al:false,ev:null,ea:null,t,canadian:true,noAlone:true,match:true,need,w:{pass:pw}};
 const ev=cn?null:simBidW(state.hands[p],p,d,state.up,t,false,1,c.bn,ex,need),ea=cn||canAlone(h,t,settings.alone)?simBidW(state.hands[p],p,d,state.up,t,true,1,c.bn,ex,need):null;
 // Pick the bid it would make first (alone only when the extra points can matter and clear the margin), then compare
 // that bid, not the better of the two, with passing (#98 review): a loner it would refuse can't carry a partnered call.
 const lone=ea!=null&&(cn||aloneWorth(need)&&ea>ev+m),call=(lone?ea:ev??-1)>=pw,al=call&&lone;
 return {call,al,ev,ea,t,canadian:cn,match:true,need,w:{pass:pw,call:ev,alone:ea}}}
function matchBid2(p,forced,state,settings,c){
 const ex=outOf(state,p),need=settings.need,d=settings.dealer;
 const r=round2Suits(state.up).map(s=>({s,ev:simBidW(state.hands[p],p,d,state.up,s,false,2,c.bn,ex,need)})).sort((a,b)=>b.ev-a.ev);
 const b=r[0],ea=canAlone(state.hands[p],b.s,settings.alone)?simBidW(state.hands[p],p,d,state.up,b.s,true,2,c.bn,ex,need):null;
 const pw=forced?null:passWin(need),m=.1*pointWorth(need);
 const lone=ea!=null&&aloneWorth(need)&&ea>b.ev+m,call=forced||(lone?ea:b.ev)>=pw,al=call&&lone; // as in round one
 return {s:call?b.s:null,al,r,ea,forced,match:true,need,w:{pass:pw,call:b.ev,alone:ea}}}
// Which computer players bid by the game score: the Hard ones (your partner is always Hard) and Easy, which bids like
// Hard (David, Dec 28). Medium keeps the points rule, and so does any table with table talk on, where the points rule
// reads the faces. And only near the end of a game, once either team needs MATCH_END points or fewer: earlier, the
// two rules bid alike, and bidding by win chance from the first hand measured no better (49.2% of 4,000 games), while
// from 4 points out it measured even (50.3% of 4,000) and drops loners whose extra points can't matter (build notes).
// The bidding check (scripts/bidcheck.js) replaces this line to compare one team's rule against the other's.
const MATCH_AWARE=true,MATCH_END=4,MATCH_TEAMS=[true,true];
const MATCH_PLAY=[true,true]; // card play by win chance too, per team (#77 part 2); bidcheck's BC_MATCH_PLAY=a,b replaces this line to compare
const winPct=x=>`${Math.round(x*100)}%`;
// Its chances in words. Passing isn't simulated: its figure is the points cutoff priced at this score, so it's called
// that; when stuck, passing isn't a legal choice and has no figure (#98 review). Round two names the suit.
const matchNums=b=>{const s=b.r?` ${b.r[0].s}`:` ${b.t}`,w=b.w;
 if(b.noAlone)return `It bids by the game score, but here the rule decided: under Canadian loner the dealer's partner can order up only alone, and going alone is off, so it had to pass.`; // forced by the rule, not by the bar (#98 review)
 return `It bids by the game score: its team needs ${b.need[0]} and the other team ${b.need[1]}. Its chance to win the game: ${w.call!=null?`calling${s} about ${winPct(w.call)}`:''}${w.alone!=null?`${w.call!=null?', ':''}going alone in${s} about ${winPct(w.alone)}`:''}${b.forced?'; stuck as dealer, passing was not a legal choice':w.pass!=null?`; the bar for passing (the points cutoff, priced at this score) is ${winPct(w.pass)}`:''}.`};
// Near the end of a game the coach goes by the chance to win the game (#77), as your partner and the Hard (and, in
// bidding, Easy) opponents do: say what the chances are and where they come from.
const winNote=need=>need?`<p class="note">Near the end of a game the coach goes by your team's chance to win the game, not by points for this hand, as your partner and Hard opponents do. Your team needs ${need[0]} and the other team ${need[1]}. Each chance comes from the simulated deals of this hand and, for the hands after it, an average-hand model: an estimate, not an exact figure.</p>`:'';
const winBidTxt=(b,r)=>{const w=b.w,list=r===1?[w.call!=null?`${S.dealer===view?'picking it up':'ordering it up'} about ${winPct(w.call)}`:null,w.alone!=null?`going alone about ${winPct(w.alone)}`:null]:[...b.r.map(x=>`${x.s} about ${winPct(x.w)}`),...(b.alones||[]).map(x=>`${x.s} alone about ${winPct(x.w)}`)];
 return ` Your team's chance to win the game: ${list.filter(Boolean).join(', ')}${w.pass!=null?`; the bar for passing (the ${fmt(TH)} cutoff, priced at this score; passing isn't simulated) is ${winPct(w.pass)}`:''}.`};
const matchNeed=V=>{const T=V.settings.target||10,m=team(V.seat);return [T-V.score[m],T-V.score[1-m]]};
// The coach's objective (#77; David, Dec 28: "By win chance, misses in points"). Where the Hard computer players bid and
// play by the chance to win the game (either team within MATCH_END points of winning, table talk off), Hint, automatic
// coaching and grading do too: the coach's suggestion is the choice with the best chance to win, so following it is
// never a miss. A miss is still measured in points: a win-chance gap divided by what one point is worth at this score
// (pointWorth), "points at this score", so points lost stays one number from game to game. Elsewhere, points for the
// hand, as before. coachNeed: [points your team needs, points the other team needs], or null when the coach goes by points.
function coachNeed(p,score=S.score,T=gameTarget(),talk=tableTalkOn()){if(!MATCH_AWARE||talk)return null;const t=team(p),n=[T-score[t],T-score[1-t]];return n[0]>0&&n[1]>0&&Math.min(...n)<=MATCH_END?n:null}
const winOf=(o,need)=>o&&o.v&&o.v.length?o.v.reduce((a,u)=>a+winAfter(u,need),0)/o.v.length:null; // a bid's simulated deals (out.v), each scored by the win chance after it
const asPts=(x,need)=>need?x/pointWorth(need):x; // a win-chance figure as points at this score
const outOf=(state,p)=>state.under&&state.under.p===p?state.under.out:null; // seat p's own face-down swap cards
const thr=(p,c=cfg(p))=>TH+(Math.random()*2-1)*c.noise;
// The Canadian loner rule applies to the dealer's partner in round one: they may order up only by going alone,
// so with going alone off they can only pass.
const canadianSeat=(p,settings=S)=>!!(settings.canadian&&p===(settings.dealer+2)%4);
// The round-one bids a seat may make: one source for the prompt, the computer players and the fixtures.
function legalBids1(p,settings=S){const o=['pass'];if(!canadianSeat(p,settings))o.push('up');if(settings.alone)o.push('up-alone');return o}
// House-rule calls a player may make before bidding starts, from their own five cards (one source for the prompt, the
// computer players and the fixtures). Ace, no face (#33): exactly one ace and four 9s or 10s (no jacks, queens or kings);
// the same dealer deals again. Allowed with stick the dealer on or off (David, Dec 28).
// Farmer's hand (#32): all five cards 9s or 10s. Each table plays one form (settings.farmer): 'redeal', the same dealer
// deals again; or 'swap', the player puts three cards face down and takes the three left after the deal, unseen, and
// only one player a hand may swap (swapped: someone already has). Allowed with stick the dealer on or off (David, Dec 28).
const isAceNoFace=h=>h.length===5&&h.filter(c=>c.r==='A').length===1&&h.every(c=>c.r==='A'||c.r==='9'||c.r==='10');
const isFarmer=h=>h.length===5&&h.every(c=>c.r==='9'||c.r==='10');
const farmerForm=st=>st&&(st.farmer==='redeal'||st.farmer==='swap')?st.farmer:'off';
// No ace, no face, no trump (#34): after trump is named and before the first lead, a player whose cards are all 9s and
// 10s with none of the trump suit (a very weak hand, though not one that can never win a trick) may call a misdeal; the same dealer deals again.
// trump: the calls after trump is named (only this one); without it, the calls before bidding.
const isNoTrump=(h,t)=>h.length===5&&h.every(c=>(c.r==='9'||c.r==='10')&&c.s!==t);
function declareCalls(h,settings=S,swapped=false,trump=null){const o=[];
 if(trump){if(settings.noTrump&&isNoTrump(h,trump))o.push('no-trump');return o}
 if(settings.aceNoFace&&isAceNoFace(h))o.push('ace-no-face');
 const f=farmerForm(settings);if(f==='redeal'&&isFarmer(h))o.push('farmer');if(f==='swap'&&!swapped&&isFarmer(h))o.push('farmer-swap');return o}
const CALL_NAME={'ace-no-face':'ace, no face',farmer:"farmer's hand",'farmer-swap':"farmer's hand",'no-trump':'no ace, no face, no trump'};
const REDEALS=new Set(['ace-no-face','farmer']); // calls that end the hand; the swap plays on
function bid1(p,state=H,settings=S,c=cfg(p)){
 const t=state.up.s,h=p===settings.dealer?[...state.hands[p],state.up]:state.hands[p];
 const o1={},oa={},ex=outOf(state,p),ev=simBidX(state.hands[p],p,settings.dealer,state.up,t,false,1,c.bn,settings.pointsNeeded,ex,o1),ea=canAlone(h,t,settings.alone)?simBidX(state.hands[p],p,settings.dealer,state.up,t,true,1,c.bn,settings.pointsNeeded,ex,oa):null;
 // Canadian loner (#35): the dealer's partner may order the up card into the dealer's hand only by going alone, so going
 // alone is always weighed there (it is the only call), whatever the usual strength test says.
 const sw=sway(p,state,lvOf(c)),bar=thr(p,c)+sw.d; // table talk: faces shown so far move the bar (#49)
 if(canadianSeat(p,settings)){
  if(!settings.alone)return {call:false,al:false,ev,ea:null,t,canadian:true,noAlone:true,sway:sw,bar,odds:{}};
  const e=ea??simBidX(state.hands[p],p,settings.dealer,state.up,t,true,1,c.bn,settings.pointsNeeded,ex,oa),call=e>=bar;return {call,al:call,ev,ea:e,t,canadian:true,sway:sw,bar,odds:{ea:oa}}}
 const call=Math.max(ev,ea??-9)>=bar,al=call&&ea!=null&&ea>ev+.1;
 return {call,al,ev,ea,t,sway:sw,bar,odds:{ev:o1,ea:ea!=null?oa:null}}}
function bid2(p,forced,state=H,settings=S,c=cfg(p)){
 const ex=outOf(state,p),r=round2Suits(state.up).map(s=>{const odds={};return {s,ev:simBidX(state.hands[p],p,settings.dealer,state.up,s,false,2,c.bn,Infinity,ex,odds),odds}}).sort((a,b)=>b.ev-a.ev);
 const oa={},b=r[0],ea=canAlone(state.hands[p],b.s,settings.alone)?simBidX(state.hands[p],p,settings.dealer,state.up,b.s,true,2,c.bn,Infinity,ex,oa):null;
 const sw=sway(p,state,lvOf(c)),bar=thr(p,c)+sw.d,call=forced||Math.max(b.ev,ea??-9)>=bar,al=call&&ea!=null&&ea>b.ev+.1; // forced calls aren't swayed
 return {s:call?b.s:null,al,r,ea,forced,sway:sw,bar,oddsA:ea!=null?oa:null}}
const bidNums1=b=>b.noAlone?`Canadian loner: the dealer's partner can order it up only by going alone, and going alone is off, so passing is the only choice.`:b.canadian?`Going alone with ${b.t} averaged ${fmt(b.ea)} points for its team. Canadian loner: as the dealer's partner, the only way to order it up is alone.${swayText(b)}`:`Calling ${b.t} averaged ${fmt(b.ev)} points for its team${b.ea!=null?`; going alone averaged ${fmt(b.ea)}`:''}.${swayText(b)}`;
const bidNums2=b=>optList(b.need?[...b.r].sort((x,y)=>y.ev-x.ev):b.r,x=>x.s)+(b.alones?b.alones.map(x=>`; ${x.s} alone ${fmt(x.ea)}`).join(''):b.ea!=null?`; ${b.r[0].s} alone ${fmt(b.ea)}`:'')+swayText(b);
// The coach's bids (Hint, automatic coaching, grading and the replay script, #81). Unlike the computer players' rule
// (bid1/bid2, unchanged), the coach weighs every legal bid: going alone in each suit you may name whenever going alone
// is allowed, however weak the hand looks, and it plays every option out on the same simulated deals (the same layouts
// of the hidden cards, from one seed per decision; the play-out itself draws nothing). It picks its candidate first,
// partnered or alone (alone when that beats partnered by more than 0.1), and only then compares that candidate with the
// pass bar, so a lone figure it turned down never carries a partnered call that is below the bar (PR #107 review).
// Stuck, it must call. It draws nothing from the game's own random numbers.
function sameDeals(key,fn){const keep=Math.random;Math.random=seeded(key);try{return fn()}finally{Math.random=keep}}
function bid1Coach(p,state=H,settings=S,c=cfg(p)){const t=state.up.s,ex=outOf(state,p),key='coach-deals-1:'+adviceKey(p),o1={},oa={};
 const sim=(al,o)=>sameDeals(key,()=>simBidX(state.hands[p],p,settings.dealer,state.up,t,al,1,c.bn,settings.pointsNeeded,ex,o));
 const ev=sim(false,o1),ea=settings.alone?sim(true,oa):null,sw=sway(p,state,lvOf(c)),bar=thr(p,c)+sw.d,need=settings.need||null;
 if(canadianSeat(p,settings)){if(!settings.alone)return {call:false,al:false,ev,ea:null,t,canadian:true,noAlone:true,sway:sw,bar,odds:{},need,...(need?{w:{pass:passWin(need)}}:{})};
  if(need){const w={pass:passWin(need),alone:winOf(oa,need)};const call=w.alone>=w.pass;return {call,al:call,ev,ea,t,canadian:true,sway:sw,bar,odds:{ea:oa},need,w}}
  const call=ea>=bar;return {call,al:call,ev,ea,t,canadian:true,sway:sw,bar,odds:{ea:oa}}}
 if(need){ // near the end of a game (#77): by the chance to win the game, as the Hard computer players bid there (matchBid1)
  const w={pass:passWin(need),call:winOf(o1,need),alone:ea!=null?winOf(oa,need):null},lone=w.alone!=null&&aloneWorth(need)&&w.alone>w.call+.1*pointWorth(need),call=(lone?w.alone:w.call)>=w.pass;
  return {call,al:call&&lone,ev,ea,t,sway:sw,bar,odds:{ev:o1,ea:ea!=null?oa:null},need,w}}
 const lone=ea!=null&&ea>ev+.1,call=(lone?ea:ev)>=bar,al=call&&lone;
 return {call,al,ev,ea,t,sway:sw,bar,odds:{ev:o1,ea:ea!=null?oa:null}}}
function bid2Coach(p,forced,state=H,settings=S,c=cfg(p)){const ex=outOf(state,p),key='coach-deals-2:'+adviceKey(p),need=settings.need||null;
 const sim=(s,al,o)=>sameDeals(key,()=>simBidX(state.hands[p],p,settings.dealer,state.up,s,al,2,c.bn,Infinity,ex,o));
 const by=need?(a,b)=>b.w-a.w:(a,b)=>b.ev-a.ev,byA=need?(a,b)=>b.w-a.w:(a,b)=>b.ea-a.ea; // near the end of a game (#77), by the chance to win
 const r=round2Suits(state.up).map(s=>{const odds={},ev=sim(s,false,odds);return {s,ev,odds,...(need?{w:winOf(odds,need)}:{})}}).sort(by);
 const alones=settings.alone?r.map(x=>{const odds={},ea=sim(x.s,true,odds);return {s:x.s,ea,odds,...(need?{w:winOf(odds,need)}:{})}}).sort(byA):[];
 const sw=sway(p,state,lvOf(c)),bar=thr(p,c)+sw.d,top=r[0],A=alones[0]||null;
 if(need){const pw=forced?null:passWin(need),lone=!!A&&aloneWorth(need)&&A.w>top.w+.1*pointWorth(need),call=forced||(lone?A.w:top.w)>=pw,al=call&&lone; // as matchBid2
  return {s:call?(al?A.s:top.s):null,al,r,ea:A?A.ea:null,forced,sway:sw,bar,oddsA:A?A.odds:null,alones,as:A?A.s:null,need,w:{pass:pw,call:top.w,alone:A?A.w:null}}}
 const lone=!!A&&A.ea>top.ev+.1,call=forced||(lone?A.ea:top.ev)>=bar,al=call&&lone; // forced calls aren't swayed
 return {s:call?(al?A.s:top.s):null,al,r,ea:A?A.ea:null,forced,sway:sw,bar,oddsA:A?A.odds:null,alones,as:A?A.s:null}}

// Live public reasons (#54): what everyone at the table sees in Why? while the hand is on. They may say only what anyone
// at the table could tell from the card or bid itself and the table (the trick, trump, who called, the rules, faces).
// Never something that comes from the player's hidden cards: not that a card was its only legal one (that says it
// held no other card of the suit led), not that it kept better cards back, not how strong its hand was. The full
// reasons, which do use its cards, wait for the hand review.
function playPub(p,c){
 const t=H.trump;
 if(!H.trick.length){
  if(eff(c,t)===t)return team(p)===team(H.maker)?"Its team called trump, so it led trump to pull out the other side's trump.":'Led trump against the makers to cut down their trump.';
  if(c.r==='A')return 'Led an off-suit ace, the card most likely to win the trick.';
  return 'Led a low off-suit card.'}
 const w=win(H),wp=pow(w.c,t,H.led);
 if(pow(c,t,H.led)>wp)return eff(c,t)===t&&H.led!==t?`Out of ${H.led}, so it trumped in to take the trick.`:'Played high enough to take the trick.';
 if(team(w.p)===team(p))return `${poss(w.p)} ${cs(w.c)} was already winning, so it didn't try to take the trick.`;
 return eff(c,t)===H.led?`Followed suit without taking the trick; the ${cs(w.c)} stays on top.`:`Couldn't follow ${H.led} and didn't take the trick, so it threw off a card.`}
function playFull(p,d,hand){
 if(!d.N)return `Held ${handTxt(hand,H.trump)}. ${cs(d.c)} was its only legal card.`;
 if(d.need)return `Held ${handTxt(hand,H.trump)}. It played out ${d.N} possible layouts of the hidden cards, using only what it could see, and plays by the game score: its team needs ${d.need[0]} and the other team ${d.need[1]}. Its estimated chance to win the game by card (from the simulation and an average-hand model of later hands): ${d.opts.map(o=>`${cs(o.c)} ${winPct(o.ev)}`).join(', ')}.`; // #77 part 2
 return `Held ${handTxt(hand,H.trump)}. It played out ${d.N} possible layouts of the hidden cards, using only what it could see. Average points for its team: `+optList(d.opts,o=>cs(o.c))+'.'}
const logIt=(p,a,pub,full,card)=>H.log.push({p,a,pub,full,card});
const lvName=p=>p%2===0?'Hard':opponentDifficulty()[0].toUpperCase()+opponentDifficulty().slice(1);
const lvNote=(p,b)=>{const d=b&&b.sway?b.sway.d:0,tt=d?` before table talk (${fmt(TH+d)} with it)`:'';return cfg(p).noise?`At ${lvName(p)} level its cutoff wobbles around ${fmt(TH)}${tt}, so it sometimes calls or passes when a stronger player wouldn't.`:`It calls at ${fmt(TH)} or better${tt}.`};
// For the live Why?: faces are public, so naming them reveals nothing about anyone's cards
const swayPub=b=>b.sway&&b.sway.from.length?` Table talk ${b.sway.d>0?'made it more careful':b.sway.d<0?'made it bolder':'evened out'}: ${b.sway.from.map(([q,f])=>faceText(q,f,true)).join(', ')}.`:'';

const nxt=p=>{let q=(p+1)%4;while(q===H.sit||q===H.dsit)q=(q+1)%4;return q};
const take=(p,id)=>{const h=H.hands[p],i=h.findIndex(c=>c.id===id);return h.splice(i,1)[0]};
/* ---------- seats and players: single-player, or pass-and-play on one phone ---------- */
// Seats are 0 South (the phone's starting holder, always a person), 1 West, 2 North, 3 East; play goes to the left.
// Single-player keeps the familiar names (You, West, Partner, East). Pass-and-play uses compass names or the
// names players typed, and `view` is the seat whose cards are shown at the bottom.
const COMPASS=['South','West','North','East'];
const humans=()=>S.table&&Array.isArray(S.table.humans)&&S.table.humans[0]?S.table.humans:[true,false,false,false];
const isHuman=p=>!!humans()[p]; // a person on this device
const isPerson=p=>!!remote.seats[p]||isHuman(p); // a person at this seat, on this device or another (#54): never given a computer player's face
const pnp=()=>humans().filter(Boolean).length>1;
const cleanName=n=>String(n||'').replace(/[^\p{L}\p{N} .'-]/gu,'').replace(/\s+/g,' ').trim().slice(0,12); // nothing that could be markup
const name=p=>!pnp()?NAMES[p]:cleanName(S.table.names&&S.table.names[p])||COMPASS[p];
const fullName=p=>{const n=pnp()&&cleanName(S.table.names&&S.table.names[p]);return n?`${n} (${COMPASS[p]})`:name(p)};
const verb=(p,a,b)=>p===0&&!pnp()?a:b;
const poss=p=>p===0&&!pnp()?'Your':`${name(p)}'s`;
let view=0,holder=-1; // holder: the seat known to have the phone; unknown (-1) at a new game or after a reload, so no hand shows until a player claims it
const covered=()=>!!H&&(H.cover||pnp()&&holder!==view);
const dirText=(from,to)=>['with you','to your left','across from you','to your right'][(to-from+4)%4];
// Before a person acts, make sure they hold the phone: cover the cards, say who to pass to, and wait for them.
async function handTo(p){
 if(!pnp()){view=0;return}
 if(holder===p&&!H.cover){view=p;return}
 await whenPlay();if(holder===p&&!H.cover){view=p;return}
 H.cover=true;H.turn=p;closeSheet();
 await ask(holder<0?`Pass the phone to ${fullName(p)}.`:`Pass to ${fullName(p)} (${dirText(holder,p)}).`,[['ready',`I'm ${name(p)}: show my cards`,'pri']]);
 H.cover=false;view=holder=p;render()}

// One way to ask any seat for a move (#53). Every bid, discard and card, from a person or a computer player, comes through
// getMove: "seat p, here are your legal moves, pick one." The answer has the form of an act in the hand record
// ({v} for a bid, {c} for a card). A seat is a computer player or a person on this device; online play adds a person on
// another device, whose move arrives from the server, and a computer player can take over a seat whose person left.
const seatKind=p=>remote.seats[p]?'remote':isHuman(p)?'here':'computer';
function legalMoves(p,req){
 if(req.kind==='declare')return ['play',...declareCalls(H.hands[p],H.record.settings,!!H.under,H.trump)];
 if(req.kind==='swap')return H.hands[p].map(c=>c.id);
 if(req.kind==='defend')return ['no','alone'];
 if(req.kind==='bid1')return legalBids1(p);
 if(req.kind==='bid2'){const o=[];for(const s of round2Suits(H.downCard)){o.push(s);if(S.alone)o.push(s+'-alone')}if(!req.forced)o.push('pass');return o}
 if(req.kind==='discard')return H.hands[p].map(c=>c.id);
 const L=legal(H.hands[p],H.led,H.trump).map(c=>c.id);return canClaimV(seatView(p))?[...L,'claim']:L}
// The decision now waiting (H.pending): bound to this hand, the game's generation, the seat and the kind, with the legal
// set fixed when it opened. Only the seat whose turn it is, in the matching phase, can be asked, and each decision is
// answered once.
function openDecision(p,ask){
 if(H.phase!==ask.kind||H.turn!==p)throw new Error(`no ${ask.kind} decision for seat ${p} now (phase ${H.phase}, seat ${H.turn}'s turn)`);
 if(H.pending)throw new Error(`a decision is already waiting (${H.pending.id}); one at a time`);
 H.rev=(H.rev|0)+1;
 return H.pending=Object.freeze({p,kind:ask.kind,forced:!!ask.forced,id:`${H.record.fair.id}:${H.record.fair.hand}:${H.rev}`,ok:Object.freeze(legalMoves(p,ask)),gen,hand:H})}
// The one check every answer passes before anything is applied (no screen needed). There must be a decision waiting
// and it must be this one (same hand and generation, not yet answered); the answer has exactly the fields
// {p,id,kind} plus v (a bid) or c (a card); it names this decision (so an answer to an earlier prompt or hand is
// refused), comes from the seat asked, is the kind asked for, and is in the legal set.
function checkMove(dec,ans){
 if(!dec||H.pending!==dec||dec.gen!==gen||dec.hand!==H)return 'no decision is waiting for this answer';
 if(!ans||typeof ans!=='object'||Array.isArray(ans))return 'no move';
 const f=dec.kind==='bid1'||dec.kind==='bid2'||dec.kind==='declare'||dec.kind==='defend'?'v':'c',extra=Object.keys(ans).filter(k=>!['p','id','kind',f].includes(k));
 if(extra.length)return `unexpected fields (${extra.join(', ')})`;
 if(ans.id!==dec.id)return `an answer to another decision (${ans.id}; this one is ${dec.id})`;
 if(ans.p!==dec.p)return `seat ${ans.p} answered seat ${dec.p}'s decision`;
 if(ans.kind!==dec.kind)return `a ${ans.kind} answer to a ${dec.kind} decision`;
 return typeof ans[f]==='string'&&dec.ok.includes(ans[f])?null:`not a legal ${dec.kind} (${ans[f]})`}
// Ask seat p for a move. The seat's answerer gets a frozen copy of the decision. Its answer is checked before anything
// happens; only then does its commit run (a person's Hint and coaching bookkeeping, a computer player's reasons). A
// refused answer changes nothing and the seat is asked again; after three refusals a computer player answers for it.
// If the hand is replaced while the seat decides, the answer is dropped and this hand's loop ends.
async function getMove(p,ask){
 for(let tries=0;;tries++){
  await gate(); // a paused game asks no one, person or computer player
  const dec=openDecision(p,ask),g0=gen,h0=H,req=Object.freeze({p,kind:dec.kind,forced:dec.forced,id:dec.id,ok:Object.freeze([...dec.ok])});
  const rp=tries?null:replayMove(p,dec);let kind=rp?'replay':tries<3?seatKind(p):'computer',m=rp||await movers[kind](p,req); // a saved move played back (#122) needs no one
  if(gen!==g0||H!==h0)throw 'x';
  if(H.pending!==dec)throw 'x'; // this request no longer owns the decision: neither clear it nor ask again
  if(kind==='remote'&&m===TAKEOVER){kind='computer';m=await moveComputer(p,req);if(gen!==g0||H!==h0||H.pending!==dec)throw 'x'} // the computer player answers this decision for the seat
  // Only this device's answerers are trusted: they may leave out who and which decision (a value they do give is
  // checked, never overwritten) and may hand back a commit for their own bookkeeping. Any other answer is the wire
  // answer exactly as sent, so a commit (or anything else extra) in it is refused.
  const local=kind==='here'||kind==='computer'||kind==='replay',raw=m&&typeof m==='object'&&!Array.isArray(m)?m:{bad:m};
  let commit=null,env=raw;if(local){({commit=null,...env}=raw);if(commit!==null&&typeof commit!=='function')env={...env,commit}}
  const ans=local?{p,id:dec.id,kind:dec.kind,...env}:env,why=checkMove(dec,ans);
  H.pending=null;
  if(!why)return {...ans,li:commit?commit():undefined};
  console.warn(`Move refused from seat ${p} (${kind}): ${why}`);if(kind==='replay')replayBroke();
  if(tries>=3)throw new Error(`move refused from seat ${p}: ${why}`)}}
// A person on this device: hand them the phone if needed, then ask on screen.
async function moveHere(p,req){
 const d=S.dealer;
 if(req.kind==='declare'){const ok=req.ok;
  if(ok.length===1){if(!watched())return {v:'play'}; // nothing to call, and no other person to see a prompt or its absence
   await handTo(p);H.turn=p;await ask(`${H.trump?'Before the first lead':'Before bidding'}: no house-rule call with these cards.`,[['play','Continue','pri']],false,true);return {v:'play'}}
  await handTo(p);H.turn=p;
  const q=ok.includes('no-trump')?`No ace, no face, no trump: with ${H.trump} trump, your hand has only 9s and 10s, none of them trump. Call a misdeal, or play it?`:ok.includes('ace-no-face')?'Ace, no face: you have one ace and only 9s and 10s. Call for a redeal, or play it?':ok.includes('farmer')?"Farmer's hand: you have only 9s and 10s. Call for a redeal, or play it?":"Farmer's hand: you have only 9s and 10s. Swap three cards for the three left after the deal, unseen, or play it?";
  autoGuide(p,ok.length);const r=await ask(q,[...ok.filter(v=>v!=='play').map(v=>[v,v==='farmer-swap'?'Swap three':v==='no-trump'?'Misdeal':'Redeal','pri']),['play','Play it']],false);
  return {v:r.v,commit:()=>{markPlayed();dailyRun('grade:'+p,()=>myDeclare(p,r.v))}}}
 if(req.kind==='defend'){await handTo(p);H.turn=p;
  autoGuide(p,2);const r=await ask(`${name(H.maker)} ${verb(H.maker,'go','goes')} alone. Defend alone? Your partner sits out, you lead, and a euchre scores 4.`,[['alone','Defend alone'],['no','With partner','pri']],false);
  return {v:r.v,commit:()=>{markPlayed();dailyRun('grade:'+p,()=>myDefend(p,r.v))}}}
 if(req.kind==='swap'){await handTo(p);H.turn=p;const n=H.under.out.length+1;H.msg=`Farmer's hand: tap a card to put face down (${n} of 3). You'll take the three cards left after the deal.`;autoGuide(p,H.hands[p].length);const id=await humanPick(H.hands[p].map(c=>c.id));return {c:id,commit:()=>{markPlayed();if(n===3)dailyRun('grade:'+p,()=>mySwap(p,H.hands[p].filter(c=>c.id!==id).map(c=>c.id)))}}}
 if(req.kind==='bid1'){let call,al;await handTo(p);
   const cn=canadianSeat(p),L1=legalBids1(p),q=cn?(L1.includes('up-alone')?'Canadian loner: order it up alone, or pass?':"Canadian loner: the dealer's partner can order up only alone, and going alone is off. Pass."):d===p?'Pick it up, or pass?':team(d)===team(p)?`Have ${name(d)} pick it up?`:`Order ${name(d)} to pick it up?`;
   autoGuide(p,cn&&!L1.includes('up-alone')?1:2);const r=await ask(q,[...(cn?(L1.includes('up-alone')?[['up','Order it up alone','pri']]:[]):[['up',d===p?'Pick it up':'Order it up','pri']]),['pass','Pass',cn&&!L1.includes('up-alone')?'pri':'']],!cn);call=r.v==='up';al=cn?call:r.al;const v=call?(al&&S.alone?'up-alone':'up'):'pass';
  return {v,commit:()=>{markPlayed();dailyRun('grade:'+p,()=>myBid(p,1,v))}}}
 if(req.kind==='bid2'){const forced=req.forced;let s,al;await handTo(p);
    const b=round2Suits(H.up).map(x=>[x,`${x} ${SN[x]}`,red(x)?'red':'']);
    if(!forced)b.push(['pass','Pass']);
    autoGuide(p,b.length);const r=await ask(forced?'Stuck! You have to name trump.':'Name trump, or pass.',b,true);
    s=r.v==='pass'?null:r.v;al=r.al;const v=s?(al&&S.alone?s+'-alone':s):'pass';
  return {v,commit:()=>{markPlayed();dailyRun('grade:'+p,()=>myBid(p,2,v,forced))}}}
 if(req.kind==='discard'){H.phase='discard';await handTo(p);H.turn=p;H.msg=`Trump is ${H.trump}. Tap a card to discard.`;autoGuide(p,H.hands[p].length);const id=await humanPick(H.hands[p].map(c=>c.id));return {c:id,commit:()=>{markPlayed();dailyRun('grade:'+p,()=>myDiscard(p,id))}}}
 await handTo(p);
    const L=legal(H.hands[p],H.led,H.trump);
    H.forced=L.length===1?L[0].id:null;
    const canFollow=H.trick.length&&H.hands[p].some(c=>eff(c,H.trump)===H.led); // judge by suit, not by count: a hand that is all one suit still follows
    H.msg=H.forced?`Only one legal card: ${cs(L[0])}. Tap it to play.`:H.trick.length?(canFollow?`Follow suit: ${H.led}`:"You can't follow suit. Play anything."):'Your lead.';
    if(req.ok.includes('claim')){H.msg='Your lead. Your cards win every trick left: claim the rest, or play a card.';autoGuide(p,L.length+1);
     const v=await new Promise((res,rej)=>{pick={ids:new Set(L.map(c=>c.id)),res:id=>{act=null;res(id)}};act={btns:[['claim','Claim the rest','pri']],aloneOpt:false,al:false,noHint:false,res:()=>{pick=null;res('claim')}};pend=rej;render()});
     if(v==='claim')return {c:'claim',commit:markPlayed};
     return {c:v,commit:()=>{markPlayed();dailyRun('grade:'+p,()=>myPlay(p,v))}}}
    autoGuide(p,L.length);const pid=await humanPick(L.map(c=>c.id));return {c:pid,commit:()=>{markPlayed();dailyRun('grade:'+p,()=>myPlay(p,pid))}}}
// A computer player: decide from what its seat can see, and log why.
async function moveComputer(p,req){
 const d=S.dealer;
 // no pause and no message while it decides, so nobody can tell that a seat could have called and chose to play on
 if(req.kind==='declare'){const D=botPick(seatView(p),req),b=D.b;if(!b)return {v:'play'};
  const pub={'ace-no-face':'Showed one ace and only 9s and 10s, so the same dealer deals again.',farmer:'Showed only 9s and 10s, so the same dealer deals again.','farmer-swap':'Had only 9s and 10s, so it swapped three cards for the three left after the deal.','no-trump':'Showed no ace, no face and no trump, so the same dealer deals again.'}[D.v];
  return {v:D.v,commit:()=>{if(D.v!=='play')logIt(p,D.v==='farmer-swap'?"Swapped a farmer's hand":`Called ${CALL_NAME[D.v]}`,pub,`Held ${handTxt(H.hands[p],null)}. ${declareNums(b)} ${D.v==='farmer-swap'?'So it swapped.':'So it called for the redeal.'}`)}}}
 if(req.kind==='defend'){H.msg='';render();await pace('think');const D=botPick(seatView(p),req),b=D.b;
  return {v:D.v,commit:()=>{logIt(p,D.v==='alone'?'Defended alone':'Defended with its partner',D.v==='alone'?'Expects to stop the loner without its partner.':'Expects its team to do better together.',`Held ${handTxt(H.hands[p],H.trump)}. ${defendNums(b)}`)}}}
 if(req.kind==='swap'){const x=botPick(seatView(p),req).c;return {c:x}} // the cards its swap decision chose to put down, one at a time
 if(req.kind==='bid1'){let call,al;
   H.msg='';render();await pace('think');const D=botPick(seatView(p),req),b=D.b;call=b.call;al=b.al;
   const a=call?(al?`Ordered up ${b.t} alone`:p===d?`Picked up ${b.t}`:`Ordered up ${b.t}`):'Passed';
   const pub=call?(al?'Expects to take tricks without its partner.':'Expects its team to take at least 3 tricks.'):`Didn't like its chances with ${b.t} as trump.`;
   const hh=p===d?[...H.hands[p],H.up]:H.hands[p];
   const full=`Held ${handTxt(H.hands[p],b.t)}${p===d?` plus the ${cs(H.up)}`:''}. Over ${cfg(p).bn} simulated deals: ${b.match?matchNums(b):`${bidNums1(b)} ${lvNote(p,b)}`}`;
  return {v:D.v,commit:()=>{logIt(p,a,pub+swayPub(b),full)}}}
 if(req.kind==='bid2'){const forced=req.forced;let s,al;
    H.msg='';render();await pace('think');const D=botPick(seatView(p),req),b=D.b;s=b.s;al=b.al;
    const a=s?`Called ${s}${al?' alone':''}`:'Passed';
    const pub=s?(forced?'Stuck as dealer, so it had to name a suit.':al?'Expects to take tricks without its partner.':'Expects its team to take at least 3 tricks.'):'No suit looked strong enough.';
    const full=`Held ${handTxt(H.hands[p],b.r[0].s)}. Over ${cfg(p).bn} simulated deals${b.match?`: ${matchNums(b)}`:`, average points by trump suit: ${bidNums2(b)}. ${lvNote(p,b)}`}${forced?' It was stuck as dealer.':''}`;
  return {v:D.v,commit:()=>{logIt(p,a,pub+swayPub(b),full)}}}
 if(req.kind==='discard'){const h6=[...H.hands[p]],x=botPick(seatView(p),req).x,full=discardWhy(h6,x,H.trump);return {c:x.id,commit:()=>{logIt(p,'Discarded a card','Picked up the up card and put one card face down.',full)}}}
    H.msg='';render();await pace('thinkPlay');
    if(req.ok.includes('claim')){const D=botPick(seatView(p),req);if(D.c==='claim')return {c:'claim',commit:()=>{logIt(p,'Claimed the rest','Its cards win every trick left.',`Held ${handTxt(H.hands[p],H.trump)}. Whatever the cards it can't see, these win every remaining trick, so it laid them down.`)}}}
    const hand=[...H.hands[p]],D=botPick(seatView(p),req),dd=D.dd,note=D.alt?` At ${lvName(p)} level it sometimes plays a weaker card on purpose; this time it chose ${cs(D.alt.c)}.`:'';
    const pub=H.hands[p].length===1?`Had no choice: ${cs(dd.c)} was its last card.`:playPub(p,dd.c),full=playFull(p,dd,hand)+note;
    return {c:dd.c.id,commit:()=>{logIt(p,`Played ${cs(dd.c)}`,pub,full,dd.c.id);return H.log.length-1}}}
// What a computer player decides, from its seat's view alone (#54): no game state H and no saved settings S, so a server
// can run it from exactly what that seat is sent. Its level comes from the table: computer partners of people play
// hard, opponents at the hand's recorded difficulty. web/tests/aiview.js runs it with H and S made to throw.
const cfgV=(V,p)=>p%2===0||V.table.seats[p].human?LVL.hard:LVL[V.settings.diff]||LVL.medium;
// The state the simulations need, rebuilt from a view: this seat's cards, and only how many cards each other seat holds.
function viewState(V){const C=id=>id?byId(id):null;
 return {hands:V.counts.map((n,q)=>q===V.seat?V.hand.map(byId):Array(n).fill(null)),up:C(V.up),trump:V.trump,maker:V.maker,alone:V.alone,sit:V.sit,dsit:V.dsit,
  tricks:[...V.tricks],trick:V.trick.map(t=>({p:t.p,c:byId(t.c)})),led:V.led,played:new Set(V.played),void:V.voids.map(v=>new Set(v)),
  picked:C(V.picked),downCard:C(V.downCard),discard:C(V.discard),under:V.swapped!=null?{p:V.swapped,out:(V.under||[]).map(byId)}:null,phase:V.phase,faces:V.faces,record:{settings:{...V.settings}}}}
// A computer player's face once trump is named, from its seat's view: its own cards, trump and the table's level.
function trumpFace(V){return pickFace(V.hand.map(byId),V.trump,lvOf(cfgV(V,V.seat)),cosmeticRandom)}
function botDecide(V,req){
 const p=V.seat,st=viewState(V),set={dealer:V.dealer,alone:!!V.settings.alone,canadian:!!V.settings.canadian},c=cfgV(V,p);
 const mt=MATCH_AWARE&&(c===LVL.hard||c===LVL.easy)&&!V.settings.tableTalk&&MATCH_TEAMS[p%2];const need=mt&&matchNeed(V),useM=mt&&Math.min(...need)<=MATCH_END;if(useM)Object.assign(set,{stick:!!V.settings.stick,need});
 // house-rule calls and defending alone near the end by the chance to win, for the players that bid that way (#77)
 if(req.kind==='declare'){if(req.ok&&req.ok.length===1)return {b:null,v:'play'}; // nothing to call
  const b=declareChoice([...st.hands[p]],p,{...V.settings,dealer:V.dealer},c,st.up,V.swapped!=null,V.trump?st:null,useM?need:null);return {b,v:b.v}}
 if(req.kind==='defend'){const b=defendChoice(p,st,V.dealer,c,useM?need:null);return {b,v:b.v}}
 if(req.kind==='swap'){const keep=farmerKeep(V.hand.map(byId)).map(c=>c.id);const x=V.hand.find(id=>!keep.includes(id));return {c:x}}
 if(req.kind==='bid1'){const b=useM?matchBid1(p,st,set,c):bid1(p,st,set,c);return {b,v:b.call?(b.al&&set.alone?'up-alone':'up'):'pass'}}
 if(req.kind==='bid2'){const b=useM?matchBid2(p,req.forced,st,set,c):bid2(p,req.forced,st,set,c);return {b,v:b.s?(b.al&&set.alone?b.s+'-alone':b.s):'pass'}}
 if(req.kind==='discard'){const x=discardChoice([...st.hands[p]],st.trump);return {x,c:x.id}}
 if(req.ok&&req.ok.includes('claim'))return {c:'claim'}; // claiming costs nothing: the same tricks, at once
 const dd=decidePlay(p,c.n,st,V.dealer,useM&&c===LVL.hard&&MATCH_PLAY[p%2]?need:null);let alt=null; // score-aware card play near the end (#77 part 2), Hard only: Easy bids like Hard but plays worse (David, Dec 28)
 if(c.err&&dd.opts.length>1&&Math.random()<c.err){alt=dd.opts[1+(Math.random()*(dd.opts.length-1)|0)];dd.c=alt.c}
 return {dd,alt,c:dd.c.id}}
/* ---------- seats on other devices (#54 part 4): decision ownership, deadlines, leaving, coming back, takeover ---------- */
// No network here: a transport (a server later, a script in the tests) is given to setRemote. A remote seat is a person
// whose device is sent each decision for its seat, with that seat's view, and answers through deliver(p, message), p
// being the seat the transport vouches for. The table, not the device, owns each decision:
// - The open decision is the seat's until its answer arrives, until its deadline passes, or, once the seat has left,
//   until its grace period runs out. Then the computer player takes that decision over, and it stays the computer's
//   even if the person comes back while it decides. The next decision is the person's again.
// - The deadline is fixed when the decision opens, and the grace period runs from the moment the seat left: leaving
//   again, or leaving and coming back, extends neither. Both are checked against the clock on every message, so a
//   timer that runs late changes nothing.
// - An answer counts only for the decision open for that seat now: a duplicate, an answer to an earlier decision or
//   a later one, or anything after a takeover changes nothing. A wrong answer to the open decision is refused by
//   checkMove like any other, and the seat is asked again.
// - Coming back (join) returns a snapshot: the revision, the seat's view, and the open decision if it is still theirs.
// Deadlines and grace periods are the caller's (no turn timer is chosen here), and time comes from the clock given,
// so the tests run on a fake clock. Offline play has no remote seats and is unchanged.
const TAKEOVER=Object.freeze({takeover:true});
const remote={seats:{},send:()=>{},clock:{now:()=>Date.now(),after:(ms,f)=>{const t=setTimeout(f,ms);return ()=>clearTimeout(t)}}};
function setRemote({send,clock}={}){if(send)remote.send=send;if(clock)remote.clock=clock}
// remoteSeat(p,{deadline,grace}): seat p is a person on another device. deadline: ms to answer (null: no limit);
// grace: ms after leaving that the seat keeps its open decision (0: the computer takes over at once). A remote seat is
// a person wherever seats are told apart (no computer player's face, the table shows a person). Its rules can't change
// while a decision is open for it. remoteSeat(p,null): back to this device's rules for the seat.
function remoteSeat(p,o){const s=remote.seats[p];
 if(o===null){if(s?.open)s.open.takeover();delete remote.seats[p];return 'here'}
 if(s?.open)return 'a decision is open for this seat'; // nothing changes while it is: the seat's waiter keeps its rules
 const deadline=o?.deadline??null,grace=o?.grace??0;
 if(s){s.deadline=deadline;s.grace=grace;return 'changed'} // the same seat, so connection state carries over
 remote.seats[p]={deadline,grace,connected:true,leftAt:null,open:null};return 'remote'}
function moveRemote(p,req){const s=remote.seats[p];
 return new Promise(res=>{
  const o={id:req.id,kind:req.kind,ok:req.ok,gen,cancel:null,due:s.deadline==null?null:remote.clock.now()+s.deadline};
  const end=v=>{if(s.open!==o)return false;s.open=null;o.cancel?.();o.cancel=null;res(v);return true};
  o.answer=a=>end(a);o.takeover=()=>end(TAKEOVER);s.open=o;
  if(expire(s))return; // away longer than the grace period already: the computer player decides
  arm(s,o);
  remote.send(p,{type:'decide',rev:H.rev|0,decision:{id:o.id,kind:o.kind,ok:[...o.ok]},deadline:o.due,view:seatView(p)})})}
// When the open decision passes to the computer player: at its deadline, or the grace period after the seat left,
// whichever is first (null: never). Both are fixed times, so leaving twice or coming back doesn't move them.
const endsAt=(s,o)=>{const g=s.connected?null:s.leftAt+s.grace;return o.due==null?g:g==null?o.due:Math.min(g,o.due)};
// Every message and every new decision is checked against the clock first, so a timer that runs late never lets a late
// answer or a late return in. At the exact instant an answer or a return still counts (the timer due then may not have
// run yet; if it has, the decision is already gone); any later, the computer player takes the decision first.
function expire(s){const o=s.open,e=o&&endsAt(s,o);if(o&&e!=null&&remote.clock.now()>e){o.takeover();return true}return false}
// The open decision's one timer, set for when it passes to the computer player.
function arm(s,o){o.cancel?.();o.cancel=null;const e=endsAt(s,o);if(e!=null)o.cancel=remote.clock.after(Math.max(0,e-remote.clock.now()),o.takeover)}
// A new game ends every open remote decision at once: its timer stops and its waiter settles, so the old hand's loop ends
// with no message needed.
function endRemoteDecisions(){for(const s of Object.values(remote.seats))if(s.open)s.open.takeover()}
function remoteSnapshot(p){const s=remote.seats[p],o=s.open&&s.open.gen===gen?s.open:null;
 return {type:'snapshot',rev:H?H.rev|0:0,view:H&&H.record?seatView(p):null,decision:o?{id:o.id,kind:o.kind,ok:[...o.ok]}:null,deadline:o?o.due:null}}
function deliver(p,msg){const s=remote.seats[p];
 if(!s)return 'not a remote seat';
 if(!msg||typeof msg!=='object'||Array.isArray(msg))return 'no message';
 expire(s);
 if(msg.type==='leave'){if(s.connected){s.connected=false;s.leftAt=remote.clock.now();if(s.open)arm(s,s.open)}return 'left'} // leaving again changes nothing
 if(msg.type==='join'){if(!s.connected){s.connected=true;s.leftAt=null;if(s.open)arm(s,s.open)}return remoteSnapshot(p)}
 if(msg.type!=='answer')return 'unknown message';
 if(!s.connected)return 'this seat has left; join first';
 const o=s.open,a=msg.answer;
 if(!o)return 'no decision is open for this seat';
 if(!a||typeof a!=='object'||a.id!==o.id)return 'an answer to another decision';
 o.answer(a);return 'delivered'}
const movers={here:moveHere,computer:moveComputer,remote:moveRemote};
// What seat p can know during a hand (#53): its own cards, the cards everyone has seen, bids, faces (not whether a face
// was a bluff), the score and the rules. Never another seat's unplayed cards, the dealer's discard (only the dealer's
// own view has it), the deal key, or a computer player's full reasons (they name its cards; the hand review shows
// them once the hand is over). The screen draws the seat holding the device from this; online, it is all the server
// sends that phone. web/tests/seatview.js checks it.
// The table's public facts: who sits where (names, person or computer), whether people share this device, the
// game's target and the next one, and whether it is a graduation game. Everyone at the table knows these.
const tableInfo=()=>({pnp:pnp(),seats:[0,1,2,3].map(p=>({name:name(p),human:isPerson(p),remote:!!remote.seats[p]})),target:gameTarget(),nextTarget:S.nextTarget??null,graduation:S.graduation?{hands:S.graduation.hands}:null,daily:S.dailyOn?{date:S.dailyOn.date}:null});
function seatView(p){
 const id=c=>c?c.id:null;
 return {seat:p,hand:H.hands[p].map(id),counts:H.hands.map(h=>h.length),dealer:S.dealer,phase:H.phase,turn:H.turn,
  up:id(H.up),down:H.down,downCard:id(H.downCard),picked:id(H.picked),discard:p===S.dealer?id(H.discard):null,
  trump:H.trump,maker:H.maker,alone:H.alone,sit:H.sit,dsit:H.dsit,say:[...H.say],trick:H.trick.map(t=>({p:t.p,c:t.c.id,li:t.li})),led:H.led,
  tricks:[...H.tricks],win:H.win,played:[...H.played],voids:H.void.map(v=>[...v]),faces:H.faces?H.faces.map(f=>f?{face:f.face}:null):null,
  score:[...S.score],settings:{...H.record.settings},fairCode:H.record.fair&&isStr(H.record.fair.code)?H.record.fair.code:null,fairCheck:fairStatus(H.record), // only a status, and only once the key is revealed
 
  result:H.phase==='done'&&H.record.result?JSON.parse(JSON.stringify(H.record.result)):null, // public once the hand is over
  table:tableInfo(),policy:{hint:graduationHint(H.phase)}, // the table decides whether Hint is offered, not the device
  under:H.under&&H.under.p===p?H.under.out.map(id):null,swapped:H.under?H.under.p:null, // a swap's face-down cards: the swapper's own
  acts:H.record.acts.filter(a=>!(a.a==='declare'&&a.v==='play'&&a.p!==p)).map(a=>(a.a==='discard'||a.a==='swap')&&a.p!==p?{p:a.p,a:a.a}:{...a}),log:H.log.map(l=>({p:l.p,a:l.a,pub:l.pub,card:l.card||null}))}}

async function playHand(){
 replayStop();replayFed=null;faceFinal=null;resumeSrc=null;faceTape={in:[],out:[]};const RS=takeResume();if(dailyResume){dailyResume=false;if(!RS&&S.dailyOn)dailyPractice()} // a new hand ends any playback still held for an old one; a daily hand that fails its full check is practice
 if(S.graduation&&!RS)S.graduation.hands++; // a resumed hand was counted when it was dealt
 if(S.pending&&!S.dailyOn&&!RS){Object.assign(S,S.pending);delete S.pending} // a resumed hand keeps its own rules; changes made during it still wait for the next // a rule change made during the daily deal waits for your own game
 const DY=S.dailyOn;if(DY&&DY.between){delete DY.between;save()}if(!DY&&!RS)S.hand=(S.hand|0)+1;if(!RS)save();const fair={key:newKey(),id:S.sid,hand:S.hand};if(RS)fair.key=RS.key;if(DY)Object.assign(fair,{key:dailyKey(DY.date,DY.n),id:'daily-'+DY.date,hand:DY.n+1});fair.code=sha256(fair.key); // the daily deal (#84): its key comes from the date
 const d=S.dealer,deck=fairDeck(fair.key,fair.id,fair.hand);
 H={hands:[0,1,2,3].map(i=>deck.slice(i*5,i*5+5)),up:deck[20],kitty:deck.slice(21,24),under:null,down:false,trump:null,maker:-1,alone:false,sit:-1,dsit:-1,claim:null,tricks:[0,0],trick:[],led:null,say:['','','',''],turn:-1,msg:'',win:-1,phase:'bid1',played:new Set(),void:[0,1,2,3].map(()=>new Set()),picked:null,downCard:null,discard:null,log:[],coach:null};
 H.record={v:1,engine:ENGINE,at:new Date().toLocaleString(),dealer:d,score:[S.score[0],S.score[1]],settings:handRules(),deal:{hands:H.hands.map(h=>h.map(c=>c.id)),up:H.up.id,kitty:H.kitty.map(c=>c.id)},fair:{code:fair.code,id:fair.id,hand:fair.hand},acts:[]};H.fair=fair;H.mine=[];
 if(DY)H.record.daily={v:DAILY_V,date:DY.date,n:DY.n,first:!!DY.first};
 if(RS)resumeInto(RS);save(); // saved before the first move, so a reload deals this same hand
 if(!pnp()&&!DY&&!RS){gameBegin();countDeal(H.hands[0],H.up)} // deal statistics (#72): every deal you see, before any call or redeal; never the daily deal, which comes from the date and not from chance
 H.msg=`${name(d)} ${verb(d,'deal','deals')}. ${cs(H.up)} is turned up.`;render();await pace('dealt');
 if(await declarations(d))return 'same'; // a house-rule call: the same dealer deals again
 await bidFaces(1);
 const setAlone=(p,al)=>{if(al&&S.alone){H.alone=true;H.sit=(p+2)%4}};
 for(let i=1;i<=4&&!H.trump;i++){
  const p=(d+i)%4;H.turn=p;let call,al;
  const m=await getMove(p,{kind:'bid1'});call=m.v!=='pass';al=m.v.endsWith('-alone');
  H.say[p]=call?(al&&S.alone?'Alone!':p===d?'Picking up':'Order up'):'Pass';
  playSay(`${name(p)}: ${H.say[p]}`);recAct({p,a:'bid',r:1,v:m.v});
  if(call){H.trump=H.up.s;H.maker=p;setAlone(p,al);if(H.faces){H.faces=null;faceSnap()}} // bidding faces end with the call
  render();await pace(isPerson(p)?'saidHuman':'said')}
 if(H.trump){
  if(H.sit!==d){
   H.hands[d].push(H.up);H.picked=H.up;H.up=null;H.phase='discard';H.turn=d;
   const m=await getMove(d,{kind:'discard'});H.discard=take(d,m.c);
   recAct({p:d,a:'discard',c:H.discard.id})}
  else H.downCard=H.up;
  H.up=null}
 else{
  H.phase='bid2';H.down=true;H.downCard=H.up;H.say=['','','',''];H.msg=`Everyone passed. ${cs(H.up)} is turned down.`;H.turn=-1;H.faces=null;faceSnap();render();await pace('turnedDown');await bidFaces(2); // round-one faces clear
  for(let i=1;i<=4&&!H.trump;i++){
   const p=(d+i)%4,forced=S.stick&&p===d;H.turn=p;let s,al;
   const m=await getMove(p,{kind:'bid2',forced});s=m.v==='pass'?null:m.v.replace('-alone','');al=m.v.endsWith('-alone');
   H.say[p]=s?(al&&S.alone?`${s} alone!`:`${s}`):'Pass';
   playSay(`${name(p)}: ${H.say[p]}`);recAct({p,a:'bid',r:2,v:m.v});
   if(s){H.trump=s;H.maker=p;setAlone(p,al);if(H.faces){H.faces=null;faceSnap()}}
   render();await pace(isPerson(p)?'saidHuman':'said')}
  if(!H.trump){if(DY){DY.n++;DY.between={dealer:S.dealer};save()} // the daily deal moves on to the day's next deal; a reload before it is dealt deals it, with the deal passed on
   H.record.result={redeal:true};H.record.fair.key=fair.key;if(!DY){S.ended={hand:S.hand,dealer:S.dealer};if(!pnp())tallyGrades();save()} /* a passed-out deal passes the deal on: saved with its tally, so a reload during Redeal still does (PR #155 review) */keepDecisions();/* a redeal's bids are tallied too (#81) */lastRecord=H.record;H.msg='Nobody called trump. Redeal.';H.turn=-1;render();await pace('redeal');return}
  H.up=null}
 await defendAlone(d);
 if(await declarations(d,true))return 'same'; // no ace, no face, no trump: the same dealer deals again
 H.phase='play';H.say=['','','',''];H.turn=-1;
 tableTalk();
 H.msg=`${name(H.maker)} ${verb(H.maker,'call','calls')} ${H.trump}${H.alone?` and ${verb(H.maker,'go','goes')} alone`:''}.${H.dsit>=0?` ${name((H.dsit+2)%4)} ${verb((H.dsit+2)%4,'defend','defends')} alone.`:''}`;
 render();await pace('trump');
 let lead=firstLead(H,d);const n=trickN(H);
 for(let k=0;k<5;k++){
  H.trick=[];H.led=null;let p=lead;
  for(let j=0;j<n;j++){
   H.turn=p;let c,li=-1;
   let m=H.claim?{c:claimMove(p).id}:await getMove(p,{kind:'play'});
   if(m.c==='claim'){H.claim={p,at:k};recAct({p,a:'claim'});H.say[p]='Claims';H.msg=`${name(p)} ${verb(p,'claim','claims')} the rest: ${handTxt(H.hands[p],H.trump)}.`;playSay(H.msg);render();await pace('said');m={c:claimMove(p).id}}
   c=take(p,m.c);if(m.li!=null)li=m.li;
   H.played.add(c.id);
   if(H.led&&eff(c,H.trump)!==H.led)H.void[p].add(H.led);
   playSay(`${name(p)} ${verb(p,'play','plays')} ${cardName(c)}.`);recAct({p,a:'play',c:c.id});H.trick.push({p,c,li});if(!H.led)H.led=eff(c,H.trump);
   H.coach=null;render();p=nxt(p)}
  const w=win(H).p;H.win=w;H.turn=-1;H.tricks[team(w)]++;
  if(H.claim&&w!==H.claim.p)H.claim=null; // never happens with a sound claim; play would go on normally
  H.msg=`${name(w)} ${verb(w,'take','takes')} the trick.`;render();if(!(H.claim&&S.claimShow==='all'))await pace('trick'); // this device may show a claim all at once
  H.win=-1;lead=w}
 H.trick=[];H.phase='done';if(!DY)S.ended={hand:S.hand,dealer:d}; // saved with the score: a reload at the result still passes the deal on (#154 review)
 const mt=team(H.maker),mk=H.tricks[mt],tn=t=>!pnp()?(t===0?'You and Partner':'West and East'):`${name(t)} and ${name(t+2)}`;
 let who,pts,m;
 const da=H.dsit>=0?(H.dsit+2)%4:-1,hs=handScore(mk,H.alone,da>=0);pts=hs.pts;
 if(hs.makers){who=mt;m=`${mk===5?'March! ':''}${tn(mt)} made it with ${mk} tricks: +${pts}.`}
 else{who=1-mt;m=da>=0?`Euchred! ${name(da)} defended alone and stopped the call: +${pts}.`:`Euchred! ${tn(1-mt)} stopped the call: +${pts}.`}
 S.score[who]+=pts;save();
 if(DY){const c=myCost(),first=!!DY.first;m+=missLine(H.mine,c);dailyDone(DY,who,pts,c);m+=first?' Daily deal: your first try is saved.':' Daily deal: practice, your first try stands.'}
 else if(!pnp()){const c=myCost();m+=missLine(H.mine,c);tallyGrades();S.stats.hands++;S.stats.lost+=c;statDay().hands++;
  {const g=gameCur(),ours=mt===0,lv=H.record.settings.diff;g.lv=g.lv==null||g.lv===lv?lv:'mixed';g.hands++;g.lost+=c;if(ours){g.call[0]++;if(hs.makers){g.call[1]++;if(mk===5)g.call[2]++}else g.call[3]++;if(H.alone){g.alone[0]++;if(hs.makers)g.alone[1]++}}else{g.their[0]++;if(!hs.makers)g.their[1]++}} // your games (#133)
  save()}
 else{const b=statBucket();b.hands++;statDay(b).hands++;save()} // points lost and wins stay single-player: they measure one player's own play
 H.record.result={maker:H.maker,trump:H.trump,alone:H.alone,...(da>=0?{defAlone:da}:{}),tricks:[...H.tricks],who,pts,score:[...S.score]};H.record.fair.key=fair.key;keepDecisions();lastRecord=H.record;
 const T=gameTarget(),over=!DY&&Math.max(...S.score)>=T;
 if(over){const b=pnp()?statBucket():S.stats,bt=targetBucket(b),x=bt[T]=bt[T]||{games:0,wins:0};x.games++;if(!pnp()&&S.score[0]>=T)x.wins++} // games by target, single-player and pass-and-play kept apart
 // Game over: count and save the whole result, and word the message, before any animation, so a reload during the
 // reveal keeps it (#43) and nothing that happens during the reveal can change it (PR #48 review).
 let overMsg=null;
 if(over&&pnp()){const w=S.score[0]>=T?0:1,b=statBucket();b.games++;statDay(b).games++;overMsg=`${m} ${w?'East and West':'North and South'} win ${S.score[w]} to ${S.score[1-w]}!`;save()}
 else if(over){const won=S.score[0]>=T;S.stats.games++;if(won)S.stats.wins++;statDay().games++;gameLogAdd(won,T);if(S.graduation){m+=won?' You graduated!':' Graduation needs a win: try again from Learn.';S.graduation=null;if(won){S.graduated=true;S.stats.graduated=1}}overMsg=`${m} ${won?'You win':'They win'} ${S.score[won?0:1]} to ${S.score[won?1:0]}!`;save()}
 if(over){const g=gen;render();await pace('reveal');if(g!==gen)throw 'x'; // the winning points are uncovered first; a new game in the meantime ends this hand here
  await ask(overMsg,[['again','Play again','pri']]);pipStage=false;headPips.hideStage();S.score=[0,0];startNextTarget();setGameTo();save();render()}
 else if(DY){await ask(m,[['next','Back to your game','pri']]);pipStage=false;headPips.hideStage();endDaily();return 'same'} // your own game carries on with its own dealer
 else{await ask(m,[['next','Next hand','pri']]);pipStage=false;headPips.hideStage()} // the next deal is never under the stage; the header's cards finish the reveal
}

// Before bidding, each player in turn from the dealer's left may make a house-rule call their cards allow (#33). While
// such a rule is on, every seat is asked every hand, whatever its cards, so the table (other devices' views, decision
// ids, whose turn it is, a pass-and-play handoff) can't tell who could have called: a seat with nothing to call answers
// "play" (a computer player at once; a person who shares the table with other people taps Continue; a lone person
// with no other person at the table, who nobody could watch, isn't shown anything). A call shows the hand to the
// table, the hand doesn't count, and the same dealer deals again; it returns true.
const callRulesOn=(st,post)=>post?!!st.noTrump:!!st.aceNoFace||farmerForm(st)!=='off';
const watched=()=>pnp()||Object.keys(remote.seats).length>0; // another person at this table, on this device or another
// post: the round after trump is named and before the first lead (#34), in the same order, skipping a seat sitting out.
async function declarations(d,post=false){
 const next=post?'play':'bid1';
 if(!callRulesOn(H.record.settings,post)){if(!post)H.phase=next;return false}
 for(let i=1;i<=4;i++){const p=(d+i)%4;if(p===H.sit||p===H.dsit)continue;
  H.phase='declare';H.turn=p;const m=await getMove(p,{kind:'declare'});recAct(post?{p,a:'declare',v:m.v,after:'trump'}:{p,a:'declare',v:m.v});
  if(m.v==='play')continue;
  if(m.v==='farmer-swap'){await farmerSwap(p);continue}
  H.say[p]=m.v==='no-trump'?'Misdeal':CALL_NAME[m.v][0].toUpperCase()+CALL_NAME[m.v].slice(1); // the long name runs into the deal chip on a phone
  H.record.result={redeal:true,call:m.v,p,same:true};H.record.fair.key=H.fair.key;if(!S.dailyOn&&!pnp()){tallyGrades();save()}keepDecisions();/* and a house-rule redeal's call (#81) */lastRecord=H.record;
  H.msg=`${name(p)} ${verb(p,'call','calls')} ${CALL_NAME[m.v]}: ${handTxt(H.hands[p],H.trump)}. ${post?'Misdeal':'Redeal'}, same dealer.`;H.turn=-1;H.phase='done';
  playSay(H.msg);render();await ask(H.msg,[['next','Next hand','pri']]);return true} // done: the hand review (and its grade) can open before the redeal
 if(!post)H.phase=next;H.turn=-1;return false}
// Defend alone (#36): against a loner, while the rule is on, each defender in turn from the dealer's left may defend
// alone; the first who does plays without its partner and leads. Nothing here is hidden: who is asked follows from
// the public bid alone.
async function defendAlone(d){if(!H.record.settings.defendAlone||!H.alone)return;
 for(let i=1;i<=4;i++){const p=(d+i)%4;if(team(p)===team(H.maker))continue;
  H.phase='defend';H.turn=p;const m=await getMove(p,{kind:'defend'});recAct({p,a:'defend',v:m.v});
  if(m.v==='alone'){H.dsit=(p+2)%4;H.say[p]='Defending alone!';playSay(`${name(p)} ${verb(p,'defend','defends')} alone.`);render();await pace(isPerson(p)?'saidHuman':'said');break}}
 H.turn=-1}
// A farmer's swap (#32): seat p puts three cards face down, one at a time, then takes the three left after the deal. Only
// p ever sees either set; the table sees that it swapped. The face-down cards stay out of play (H.under).
async function farmerSwap(p){
 H.under={p,out:[]};H.say[p]="Farmer's hand";H.msg=`${name(p)} ${verb(p,'have','has')} a farmer's hand and ${verb(p,'swap','swaps')} three cards.`;playSay(H.msg);render();
 for(let k=0;k<3;k++){H.phase='swap';H.turn=p;const m=await getMove(p,{kind:'swap'});const c=take(p,m.c);H.under.out.push(c);recAct({p,a:'swap',c:c.id})}
 H.hands[p].push(...H.kitty);H.kitty=[];H.turn=-1;render();await pace('said')}
async function loop(){const g=gen;while(g===gen){const r=await playHand();if(r!=='same')S.dealer=(S.dealer+1)%4;delete S.ended;save()}}
function run(){loop().catch(e=>{if(e!=='x')console.error(e)})}
function newGame(graduation=false,table){replayStop();if(S.stats)S.stats.cur=blankCur(); /* a game left unfinished isn't in Your games (#133) */resumeFrom=null;dailyResume=false;resumeSrc=null;faceFinal=null;if(S.dailyOn)endDaily();headPips.reset();if(table!==undefined)S.table=table;if(graduation)S.table=null;S.graduation=graduation?{hands:0}:null;view=0;holder=-1;/* whoever pressed New game or Start may not be South: cover until the first player claims the phone */gen++;if(pend){const r=pend;pend=null;r('x')}endRemoteDecisions();act=null;pick=null;closeSheet();S.score=[0,0];startNextTarget();setGameTo();S.dealer=Math.random()*4|0;save();run()}

/* ---------- daily deal (#84) ---------- */
// One deal a day, the same for everyone on this version: the deal, the dealer and the rules come from the date, by
// this phone's own calendar (local midnight starts a new one, as people expect of a daily puzzle). The key is derived
// from the date, so the deal can't be secret: anyone who reads this code could work it out ahead. Scores stay on this
// phone and are practice, not a verified ranking. Your first try of the day is the one kept; it is marked as started
// the moment you start it, so a reload or a New game can't turn a second look into a first try. Hint used on the first
// try marks it as assisted. Standard rules, Medium opponents, single-player; your own game is put aside and comes back
// exactly as it was (score, dealer, rules, players), with a new deal if you left a hand unfinished. The same choices
// meet the same plays on any phone (dailyRun). A deal nobody calls moves to the day's next deal.
// Same choices, same game (#84 review): during the daily deal every computer decision and every grade of your own
// choices draws its random numbers from a stream of its own, seeded from the day's deal, the seat and how many moves
// have been made. So the same choices meet the same plays on any phone, whatever Hint or the screen did in between.
// Math.random is put back at once, so nothing of the daily deal reaches your own game.
const dayStream=str=>seeded(str); // the same seeded stream the coach's advice uses (#83)
function dailyRun(tag,fn){const D=S.dailyOn;if(!D)return fn();const keep=Math.random;
 Math.random=dayStream(`euchre-daily-${DAILY_V}:${D.date}:${D.n}:${tag}:${H&&H.record?H.record.acts.length:0}`);try{return fn()}finally{Math.random=keep}}
const botPick=(V,req)=>dailyRun(`bot:${V.seat}:${req.kind}`,()=>botDecide(V,req));
const DAILY_V=1,DAILY_RULES={stick:true,alone:true,canadian:false,tableTalk:false,aceNoFace:false,farmer:'off',noTrump:false,defendAlone:false,claim:false,diff:'medium'};
const localDate=(t=new Date())=>`${t.getFullYear()}-${pad2(t.getMonth()+1)}-${pad2(t.getDate())}`;
const dailyKey=(date,n)=>sha256(`euchre-daily-${DAILY_V}:${date}:${n}`);
const dailyDealer=date=>parseInt(sha256(`euchre-daily-${DAILY_V}:${date}:dealer`).slice(0,8),16)%4;
const dailyBook=()=>{if(!S.daily||typeof S.daily.days!=='object'||!S.daily.days)S.daily={days:{}};return S.daily.days};
function startDaily(){if(S.dailyOn)return;replayStop();resumeFrom=null;dailyResume=false;resumeSrc=null;faceFinal=null;const date=localDate(),book=dailyBook(),day=book[date]=book[date]||{plays:0,first:null},first=!day.first;
 const resume={score:S.score.slice(),dealer:S.dealer,gameTo:S.gameTo,table:S.table??null,graduation:S.graduation??null,rules:Object.fromEntries(Object.keys(DAILY_RULES).map(k=>[k,S[k]]))};
 day.plays++;if(first)day.first={status:'unfinished'}; // counted as your first try from the moment it starts
 headPips.reset();gen++;if(pend){const r=pend;pend=null;r('x')}endRemoteDecisions();act=null;pick=null;closeSheet();view=0;holder=-1;
 Object.assign(S,DAILY_RULES);S.table=null;S.graduation=null;S.score=[0,0];S.dealer=dailyDealer(date);S.dailyOn={date,n:0,first,assisted:false,resume};save();setMode('play');run()}
// Starting the daily deal in the middle of one of your own hands sets that hand aside for good: say so first.
const handOn=()=>!!(H&&H.record&&H.record.acts.length&&!H.record.result&&H.phase!=='done'&&!S.dailyOn);
function dailyAsk(){if(!handOn())return startDaily();
 openSheet('Daily deal',`<p>You're in the middle of a hand. If you play the daily deal now, that hand is dropped and won't count. When you come back, your game carries on with the same score and dealer, and a new deal.</p><div class="rrow"><button class="btn pri" id="dyGo">Play the daily deal</button><button class="btn" id="dyNo">Keep playing my hand</button></div>`);
 $('dyGo').addEventListener('click',()=>{closeSheet();startDaily()});$('dyNo').addEventListener('click',()=>{closeSheet();setMode('play')})}
// A daily try that can't carry on (#122): the first try was already used, so this is practice, from the start at 0–0.
let dailyResume=false;
function dailyPractice(){const D=S.dailyOn;D.first=false;D.assisted=false;D.n=0;delete D.between;S.score=[0,0];S.dealer=dailyDealer(D.date);save()}
function endDaily(){const D=S.dailyOn;if(!D)return;const R=D.resume||{};
 Object.assign(S,R.rules||{});S.score=Array.isArray(R.score)?R.score:[0,0];S.dealer=R.dealer??0;S.gameTo=R.gameTo;S.table=R.table??null;S.graduation=R.graduation??null;S.dailyOn=null;headPips.reset();save()}
function dailyDone(D,who,pts,lost){const day=dailyBook()[D.date];if(!day)return;const us=who===0?pts:-pts;
 const r={status:'done',us,tricks:H.tricks[0],made:H.maker>=0&&team(H.maker)===0,alone:!!H.alone,lost:Math.round(lost*10)/10,assisted:!!D.assisted};
 if(D.first){day.first=r;D.first=false}else day.last=r;D.finished=true;save()} // finished: a reload now goes back to your own game
const trickWord=n=>`${n} trick${n===1?'':'s'}`;
const dailyOutcome=(r,we='you')=>r.made?(r.us>0?`${we==='we'?'We':'Your side'} made it${r.alone?' alone':''} with ${trickWord(r.tricks)}: +${r.us}`:`${we==='we'?'We were':'Your side was'} euchred${r.alone?' alone':''}, ${trickWord(r.tricks)}: −${-r.us}`):(r.us>0?`${we==='we'?'We':'Your side'} euchred them: +${r.us}`:`They made it${r.alone?' alone':''}: −${-r.us}`);
const dailyLine=r=>!r?'Not played yet.':r.status!=='done'?'Started but not finished: that was your first try.':`${dailyOutcome(r)}. ${r.lost.toFixed(1)} points lost to your choices${r.assisted?', with Hint':''}.`;
const dateWords=date=>{const [y,m,d]=date.split('-').map(Number);return `${['Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec'][m-1]} ${d}, ${y}`};
// Days in a row, ending today or yesterday, with a finished first try.
function dailyStreak(today=localDate()){const book=dailyBook();let n=0,t=new Date(+today.slice(0,4),+today.slice(5,7)-1,+today.slice(8,10));
 if(!(book[today]&&book[today].first&&book[today].first.status==='done'))t.setDate(t.getDate()-1);
 for(;;){const k=localDate(t),r=book[k]&&book[k].first;if(!r||r.status!=='done')return n;n++;t.setDate(t.getDate()-1)}}
// Text to share: the result only, never the cards, so it gives nothing away to someone who hasn't played.
const dailyShare=date=>{const r=dailyBook()[date]?.first;return r&&r.status==='done'?`Euchre daily deal, ${dateWords(date)}: ${dailyOutcome(r,'we')}. ${r.lost.toFixed(1)} points lost. First try${r.assisted?', with Hint':', no hints'}.`:''};
function dailyCard(){const date=localDate(),day=dailyBook()[date],r=day&&day.first,st=dailyStreak(date);
 return `<div class="lv how1"><div><b>Daily deal · ${dateWords(date)}</b><p>${esc(dailyLine(r))}</p><small>${st?`${st} day${st>1?'s':''} in a row. `:''}The same deal for everyone today, standard rules, Medium opponents. Your first try counts${r?'; replays are practice':''}. Results stay on this phone.</small></div><div class="dbtn"><button class="btn${r?'':' pri'}" data-daily>${r?'Play again':'Play'}</button>${r&&r.status==='done'?'<button class="btn" data-dshare>Share</button>':''}</div></div>`}
function openDailyShare(){const date=localDate(),t=dailyShare(date);if(!t)return;
 openSheet('Daily deal',`<p class="note">Your result only, no cards, so it spoils nothing. Everyone gets the same deal today, and the same choices meet the same plays. The deal comes from the date, so it isn't secret, and results stay on this phone: practice, not a ranking.</p><textarea id="dyT" rows="3" readonly>${esc(t)}</textarea><div class="rrow"><button class="btn pri" id="dyCopy">Copy</button><span id="dySt" aria-live="polite"></span></div>`);
 $('dyCopy').addEventListener('click',async()=>{try{await navigator.clipboard.writeText($('dyT').value);$('dySt').textContent='Copied.'}catch(e){$('dyT').focus();$('dyT').select();$('dySt').textContent="Couldn't copy: it's selected, so copy it yourself."}})}

/* ---------- coach (hint for you, from your own cards only) ---------- */
function graduationHint(phase){return !S.graduation||S.graduation.hands<=2||(S.graduation.hands<=4&&phase.startsWith('bid'))}
/* ---------- stats: measured on this device for beta testing (business-model question #14) ---------- */
// A "hint" counts once per real decision in a real game: a bid, the dealer's discard, or a play with more
// than one legal card. Forced plays, repeat taps on the same decision and Learn mode don't count.
const pad2=n=>String(n).padStart(2,'0');
const dayKey=(d=new Date())=>`${d.getFullYear()}-${pad2(d.getMonth()+1)}-${pad2(d.getDate())}`; // local date
const blankPnp=()=>({days:{},games:0,hands:0});
const blankStats=()=>({days:{},games:0,wins:0,hands:0,lost:0,graduated:0,pnp:blankPnp()});
// Your games (#133): each finished single-player game, newest last (the last GLOG_MAX), from a running record of the
// game in progress (cur). Kept from the first game finished with this version on; the totals above go back further.
// For each hand, from your team's side: calls made by your team and how they went, the other side's calls and how
// often you euchred them, and loners your team called. Hints and guides count once per real decision, as above.
const GLOG_MAX=200,blankCur=()=>({d:null,from:null,lv:null,hands:0,hints:0,guides:0,lost:0,call:[0,0,0,0],their:[0,0],alone:[0,0]}); // call: called, made, marched, euchred; their: called, euchred by you; alone: called, made
// from: the score when this record began. Only a record that began at 0-0 holds the whole game (PR #160 review): a game
// already under way (an older save, or Reset statistics mid-game) counts in the totals but isn't kept in Your games.
// A record begins as a fresh hand is dealt (gameBegin), so it sees every hint and guide from the first decision. One
// found missing at any other time (a hand resumed from a save made before records, whose hints were counted then and
// won't be again) is partial from the start (from -1), so a helped game can't be kept as unhelped (PR #160 review).
// lv: the opponents' level of each hand as played, or 'mixed' once it changed between hands.
const curOk=c=>!!c&&typeof c==='object'&&Array.isArray(c.call);
function gameCur(){const st=S.stats;if(!curOk(st.cur))st.cur={...blankCur(),from:[-1,-1]};const c=st.cur;if(!c.d)c.d=dayKey();if(!Array.isArray(c.from))c.from=[S.score[0]|0,S.score[1]|0];return c}
function gameBegin(){const st=S.stats;if(!curOk(st.cur))st.cur=blankCur();gameCur()} // a fresh deal, not a resumed hand
function gameLogAdd(won,T){const st=S.stats,c=gameCur();if(!Array.isArray(st.log))st.log=[];
 if(c.from[0]||c.from[1]){st.cur=blankCur();return} // not the whole game: not kept
 st.log.push({d:c.d,end:dayKey(),won:!!won,us:S.score[0],them:S.score[1],to:T,diff:c.lv||S.diff,hands:c.hands,hints:c.hints,guides:c.guides,lost:+c.lost.toFixed(3),call:c.call,their:c.their,alone:c.alone});
 while(st.log.length>GLOG_MAX)st.log.shift();st.cur=blankCur()}
// Pass-and-play is counted in its own bucket (S.stats.pnp): its hints are spread over several people, so they
// must not mix into the single-player hint measure ("days with 4+"), but its days still show the app was used.
const statBucket=()=>{if(!pnp())return S.stats;if(!S.stats.pnp||typeof S.stats.pnp.days!=='object')S.stats.pnp=blankPnp();return S.stats.pnp};
function statDay(st=statBucket()){const k=dayKey();if(!st.days[k]){st.days[k]={hints:0,hands:0,games:0,played:false};const ks=Object.keys(st.days).sort();while(ks.length>60)delete st.days[ks.shift()]}return st.days[k]}
// Any bid, discard or play you make in a real game marks the day as played, so days without hints still count.
function markPlayed(){const d=statDay();if(!d.played){d.played=true;save()}}
function countHint(ph){
 const key=adviceKey(view),ch=H.choices&&H.choices.k===key?H.choices.n:null; // the seat, the decision and its choices, as automatic guidance counts them (#83 review)
 const real=ch!=null?ch>1:ph==='declare'||ph==='defend'||ph==='swap'||ph==='bid1'||ph==='bid2'||ph==='discard'||(ph==='play'&&legal(H.hands[view],H.led,H.trump).length>1); // each of a swap's three picks is its own decision, and so is a declaration after trump (PR #92 review)
 if(!real||(H.hinted=H.hinted||new Set()).has(key))return;
 H.hinted.add(key);if(ph==='swap')H.swapHelp='hint';statDay().hints++;if(!pnp()&&!S.dailyOn)gameCur().hints++;save()}
// Games by points to win. Every game before this setting existed was to 10, so the first time a bucket is used its
// lifetime totals are carried over as games to 10. Pass-and-play has its own (games only: no one player's wins).
function targetBucket(b){if(!b.byTarget){b.byTarget={};if(b.games)b.byTarget[10]={games:b.games,wins:b.wins||0}}return b.byTarget}
// Shown only once a game to something other than 10 was played.
const byTargetText=(st=S.stats,withWins=true)=>{const b=st&&st.byTarget||{},ks=Object.keys(b).map(Number).sort((a,c)=>a-c);return ks.some(k=>k!==10)?ks.map(k=>`to ${k}: ${b[k].games}${withWins?` (${b[k].wins} won)`:''}`).join(', '):''};
const byTargetRow=row=>{const t=byTargetText();return t?row('Games by points to win',esc(t)):''};
// Deal statistics (#72): over every deal you are dealt in a single-player game, how often four things happened, beside
// what fair dealing predicts. Each deal adds its exact fair-dealing chance given the up card (e) and that chance's
// variance (v), so the totals give the expected count and how far chance alone can move it. Bowers and "no trump" are
// counted for the turned-up suit, which the deal alone fixes: the trump that gets called depends on everyone's cards,
// so a count against called trump has no fair-dealing figure to compare with.
const DEAL_STATS=[['bower','Dealt the right or left bower of the turned-up suit'],['upJack','The up card was a jack'],['noTrump','Dealt no card of the turned-up suit (counting its left bower)'],['low','Dealt three or more 9s and 10s']];
const nCk=(n,k)=>{if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-k+i)/i;return r};
const hyperAtLeast=(N,K,n,m)=>{let t=0;for(let x=m;x<=n;x++)t+=nCk(K,x)*nCk(N-K,n-x);return t/nCk(N,n)}; // P(at least m of K marked cards in n drawn from N)
function dealOdds(hand,up){ // the fair-dealing chance of each event given the up card, and whether it happened
 const t=up.s,isT=c=>eff(c,t)===t,upLow=up.r==='9'||up.r==='10';
 return {bower:{p:up.r==='J'?5/23:hyperAtLeast(23,2,5,1),hit:hand.some(c=>c.r==='J'&&isT(c))},
  upJack:{p:4/24,hit:up.r==='J'},
  noTrump:{p:nCk(17,5)/nCk(23,5),hit:!hand.some(isT)},
  low:{p:hyperAtLeast(23,upLow?7:8,5,3),hit:hand.filter(c=>c.r==='9'||c.r==='10').length>=3}}}
// before: single-player hands finished before deal tracking began (#72 review): their deals weren't recorded, so the
// screen says so rather than calling the count "all time".
const blankDeal=(before=0)=>({n:0,k:{},e:{},v:{},before});
function countDeal(hand,up){
 const D=S.stats.deal&&typeof S.stats.deal.k==='object'?S.stats.deal:(S.stats.deal=blankDeal(S.stats.hands|0)),o=dealOdds(hand,up);D.n++;
 for(const[id]of DEAL_STATS){const{p,hit}=o[id];D.k[id]=(D.k[id]||0)+(hit?1:0);D.e[id]=(D.e[id]||0)+p;D.v[id]=(D.v[id]||0)+p*(1-p)}
 save()}
const DEAL_LABEL=Object.fromEntries(DEAL_STATS);
const DEAL_MIN=20; // fewer deals than this: too few for a range to mean much
// For each event: your count and percent, the fair-dealing percent, and a rough range of ordinary chance variation for
// this many deals: the expected count plus or minus 1.96 standard deviations, rounded outward to whole deals. Rounding
// outward makes it conservative: fair dealing lands inside at least 19 times in 20 (dealstats.js checks this exactly),
// far more often at 20 deals. It is not an exact test, and four ranges are shown, so the screen never says how often
// one of them "should" be outside (#72 review).
function dealSummary(st=S.stats){
 const D=st&&st.deal&&typeof st.deal.k==='object'?st.deal:blankDeal(),n=D.n,pc=x=>n?Math.round(100*x/n):0;
 return {n,before:D.before|0,rows:DEAL_STATS.map(([id])=>{const k=D.k[id]||0,e=D.e[id]||0,sd=Math.sqrt(D.v[id]||0);
  const lo=Math.max(0,Math.floor(e-1.96*sd)),hi=Math.min(n,Math.ceil(e+1.96*sd));
  return {id,k,you:pc(k),fair:pc(e),lo:pc(lo),hi:pc(hi),loK:lo,hiK:hi,out:n>=DEAL_MIN&&(k<lo||k>hi)}})}}
const dealLine=x=>x.n?` Deals tracked (single-player, ${x.n}${x.before?`; ${x.before} earlier ${x.before===1?'hand':'hands'} not tracked`:''}): `+x.rows.map(r=>`${DEAL_LABEL[r.id].toLowerCase()} ${r.you}% (fair ${r.fair}%${x.n>=DEAL_MIN?`, rough chance range ${r.lo}-${r.hi}%`:''})`).join('; ')+'.':'';
function dealSection(){
 const x=dealSummary(),enough=x.n>=DEAL_MIN;
 const rows=x.rows.map(r=>`<div class="ds"><b>${esc(DEAL_LABEL[r.id])}</b><div class="dsn"><span>You: <code>${r.you}%</code> <small>(${r.k} of ${x.n})</small></span><span>Fair dealing: <code>${r.fair}%</code></span></div>${enough?`<div class="note">Fair dealing usually lands from ${r.lo}% to ${r.hi}% in ${x.n} deals.${r.out?' Yours is outside that range.':''}</div>`:''}</div>`).join('');
 return `<h3 class="dh3">Your tracked deals</h3>${x.n?`${rows}<p class="note">${enough?`Counted over every deal you were dealt in a single-player game (${x.n}), redeals included. Each range is rough (a normal approximation, rounded outward to whole deals); fair dealing lands inside it at least 19 times in 20. With four measures, a result outside its range can happen by chance; on its own it isn't evidence the deals are unfair.`:`${x.n} ${x.n===1?'deal':'deals'} so far. The ranges show after ${DEAL_MIN} deals; until then chance moves these numbers a lot.`} Bowers and trump are counted for the turned-up suit, which the deal alone decides; the suit that gets called depends on everyone's cards, so it can't be compared with fair odds.${x.before?` Deals in the ${x.before} ${x.before===1?'hand':'hands'} you played before deal tracking began weren't recorded.`:''}</p>`:'<p class="note">No deals tracked yet. Every deal you are dealt in a single-player game counts here, from now on.</p>'}`}
function statsSummary(now=new Date()){
 const st=S.stats,today=dayKey(now),c=new Date(now);c.setDate(c.getDate()-29);const cut=dayKey(c); // 30 local calendar dates, today included
 const recent=b=>Object.entries(b&&b.days||{}).filter(([k,v])=>k>=cut&&k<=today&&(v.played||v.hands||v.hints));
 const days=recent(st),hints=days.map(([,v])=>v.hints),total=hints.reduce((a,b)=>a+b,0);
 const P=st.pnp||blankPnp(),pd=recent(P),ph=pd.reduce((a,[,v])=>a+v.hints,0);
 const pnpx={daysPlayed:pd.length,avgHints:pd.length?+(ph/pd.length).toFixed(1):0,games:P.games||0,hands:P.hands||0};
 return {pnp:pnpx,anyDays:new Set([...days,...pd].map(([k])=>k)).size,today:(st.days[today]||{}).hints||0,daysPlayed:days.length,days4plus:hints.filter(h=>h>=4).length,avgHints:days.length?+(total/days.length).toFixed(1):0,maxHints:hints.length?Math.max(...hints):0,
  games:st.games,wins:st.wins,hands:st.hands,avgLost:st.hands?+(st.lost/st.hands).toFixed(2):0,graduated:st.graduated,deal:dealSummary(st)}}
const statsLine=x=>`Tester stats (this phone). Last 30 days: ${x.daysPlayed} days played; hints on real decisions ${x.avgHints} per playing day (most ${x.maxHints}); ${x.days4plus} days with 4 or more. Today: ${x.today} hints. All time: ${x.games} games, ${x.wins} won, ${x.hands} hands, ${x.avgLost} points lost per hand; graduated: ${x.graduated?'yes':'not yet'}.${x.pnp&&(x.pnp.daysPlayed||x.pnp.games||x.pnp.hands)?` Pass-and-play (counted separately): last 30 days ${x.pnp.daysPlayed} days played, ${x.pnp.avgHints} hints per playing day; all time ${x.pnp.games} games, ${x.pnp.hands} hands. Days played in either mode (30): ${x.anyDays}.`:''}${dealLine(x.deal||{n:0})}`;
// Your games (#133, from the local record): finished single-player games in a period. g10: the last 10 games; d30
// (the default) and d90: games finished in the last 30 or 90 local calendar dates, today included; all: every game kept.
const GRANGE=[['g10','10 games'],['d30','30 days'],['d90','90 days'],['all','All']];let gRange='d30';
function gamesSummary(range='d30',log=S.stats.log,now=new Date()){
 const L=Array.isArray(log)?log.filter(g=>g&&typeof g==='object'&&Array.isArray(g.call)):[],days=+(/^d(\d+)$/.exec(range)||[])[1];
 let G=L;if(range==='g10')G=L.slice(-10);else if(days){const c=new Date(now);c.setDate(c.getDate()-(days-1));const cut=dayKey(c);G=L.filter(g=>g.end>=cut)}
 const sum=f=>G.reduce((a,g)=>a+(+f(g)||0),0),help=g=>(g.hints|0)+(g.guides|0)>0,part=f=>{const X=G.filter(f);return {n:X.length,w:X.filter(g=>g.won).length}};
 return {range,n:G.length,kept:L.length,w:G.filter(g=>g.won).length,hands:sum(g=>g.hands),lost:sum(g=>g.lost),
  call:[0,1,2,3].map(i=>sum(g=>g.call[i])),their:[0,1].map(i=>sum(g=>g.their&&g.their[i])),alone:[0,1].map(i=>sum(g=>g.alone&&g.alone[i])),
  helped:part(help),plain:part(g=>!help(g)),diff:Object.fromEntries(['easy','medium','hard','mixed'].map(d=>[d,part(g=>g.diff===d)]))}}
const ofN=(k,n)=>n?`${k} of ${n} (${Math.round(100*k/n)}%)`:'none yet';
function gamesSection(range=gRange){const x=gamesSummary(range),row=(k,v)=>`<div class="dk"><span>${k}</span><code>${esc(v)}</code></div>`;
 const btns=`<div class="rrow" role="group" aria-label="Which games: the last 10, the last 30 or 90 days, or all kept">${GRANGE.map(([v,l])=>`<button class="btn gyb" data-gr="${v}" aria-pressed="${v===range}">${l}</button>`).join('')}</div>`;
 if(!x.n)return `<h3 class="dh3">Your games</h3>${btns}<p class="note">${x.kept?'No finished games in this period.':'No finished games kept yet.'} Games you play from the start to the finish against the computer are kept here (the last ${GLOG_MAX}); the all-time totals below go back further.</p>`;
 const few=x.n<5?`<p class="note">Only ${x.n} ${x.n===1?'game':'games'}: too few to read much into.</p>`:'';
 const d=Object.entries(x.diff).filter(([,v])=>v.n).map(([k,v])=>`${({easy:"Easy",medium:"Medium",hard:"Hard",mixed:"Level changed mid-game"})[k]} ${v.w} of ${v.n}`).join(', ');
 return `<h3 class="dh3">Your games</h3>${btns}${few}${row('Games won',ofN(x.w,x.n))}${row('Hands',x.hands)}${row('Points lost per hand',x.hands?(x.lost/x.hands).toFixed(2):'none yet')}
  ${row('Your team called',x.call[0]?`${x.call[0]}: made ${ofN(x.call[1],x.call[0])}, ${x.call[2]} marched, euchred ${x.call[3]}`:'none yet')}
  ${row('They called',x.their[0]?`${x.their[0]}: you euchred ${ofN(x.their[1],x.their[0])}`:'none yet')}
  ${row('Loners (your team)',x.alone[0]?`made ${ofN(x.alone[1],x.alone[0])}`:'none yet')}
  ${row('With a hint or guide',x.helped.n?`won ${ofN(x.helped.w,x.helped.n)}`:'no games')}${row('No help',x.plain.n?`won ${ofN(x.plain.w,x.plain.n)}`:'no games')}${d?row('By opponents',d):''}
  <p class="note">Single-player games only; pass-and-play and the Score tab are kept apart. "Points lost" is the coach's measure of your card plays. A game counts as helped if you asked for a hint or had automatic coaching on any real decision in it. Only whole games are kept: a game already under way when this record began, or when statistics were reset, counts in the totals below but not here.</p>`}
function openStats(){hold('modal',true); // Stats and Players cover the table: the game waits behind them (#123)
 const x=statsSummary(),row=(k,v)=>`<div class="dk"><span>${k}</span><code>${esc(v)}</code></div>`;
 openSheet('Stats',`<p class="note">Kept only on this phone. Hints count once per real decision in a real game: a bid, a discard, or a play with more than one legal card.</p>
  <div id="gyBox">${gamesSection()}</div>
  <h3 class="dh3">Hints on real decisions</h3>${row('Today',x.today)}${row('Days played (30)',x.daysPlayed)}${row('Per playing day',x.avgHints)}${row('Most in a day',x.maxHints)}${row('Days with 4+',x.days4plus)}
  <h3 class="dh3">Games (all time)</h3>${row('Played',x.games)}${row('Won',x.wins)}${row('Hands',x.hands)}${row('Points lost per hand',x.avgLost)}${row('Graduated',x.graduated?'Yes':'Not yet')}${byTargetRow(row)}
  <h3 class="dh3">Pass-and-play (counted separately)</h3>${row('Days played (30)',x.pnp.daysPlayed)}${row('Hints per playing day',x.pnp.avgHints)}${row('Games (all time)',x.pnp.games)}${row('Hands (all time)',x.pnp.hands)}${row('Days played, either mode (30)',x.anyDays)}${byTargetText(S.stats.pnp,false)?row('Games by points to win',esc(byTargetText(S.stats.pnp,false))):''}
  <p class="note">Pass-and-play hints are shared by everyone at the table, so they're kept out of the single-player hint numbers above.</p>
  ${dealSection()}
  <div class="rrow"><button class="btn pri" id="stCopy">Copy stats</button><span id="stSt" class="note" aria-live="polite"></span></div>
  <textarea id="stT" rows="4" readonly aria-label="Stats text">${esc(statsLine(x))}</textarea>`);
 $('gyBox').addEventListener('click',e=>{const b=e.target&&e.target.closest&&e.target.closest('[data-gr]');if(!b)return;gRange=b.dataset.gr;$('gyBox').innerHTML=gamesSection(gRange);const f=$('gyBox').querySelector&&$('gyBox').querySelector(`[data-gr="${gRange}"]`);if(f&&f.focus)f.focus()});
 $('stCopy').addEventListener('click',async()=>{try{await navigator.clipboard.writeText($('stT').value);$('stSt').textContent='Copied.'}catch(e){$('stT').focus();$('stT').select();$('stSt').textContent="Couldn't copy here. The text is selected: copy it from the box."}})}

// Your data (#131, phase 1). What the game keeps, what leaves the phone, and three separate resets, each confirmed on
// its own panel with what it clears and what it keeps. Everything lives in one browser storage entry, 'euchre1', so
// Erase all removes only that entry (never anything else the browser holds for this site) and reloads the page.
//  - Reset preferences: this device's looks and feel (SETTING_OWNERS.device), back to their defaults. Rules, the game
//    and your record stay.
//  - Reset statistics: games, hands, hints, deal statistics and decision tallies (S.stats, S.grades). The game, the
//    daily deal's results (a first try stays used), lessons, graduation, the Score tab and preferences stay.
//  - Erase all: everything, the Score tab included; the next launch starts fresh.
const DATA_TXT=`<h3 class="dh3">What this game keeps</h3><p>Only on this device, in this browser's storage for the game's page: your settings and house rules, the game in progress, your statistics and decision tallies, lessons and graduation, daily deal results, and the Score tab. There is no account.</p>
<h3 class="dh3">What leaves this device</h3><p>The game itself sends nothing over the internet. Text you copy (a hand report, Stats or a deal check) leaves only if you paste it somewhere. The page loads its typefaces from Google Fonts, which, like any website a browser visits, sees your device's internet address; the site that serves the game can see the same.</p><p>Inside Claude, the game also hands its current state to the Claude page around it, so an update to the game carries on where you were. What Claude keeps of that copy is up to Claude. After Erase all, the game hands over nothing and won't take an old copy back.</p>`;
function openData(){hold('modal',true);
 openSheet('Your data',`${DATA_TXT}<h3 class="dh3">Start fresh</h3><div class="dkb"><button class="btn sm" id="dPrefs">Reset preferences</button><button class="btn sm" id="dStats">Reset statistics</button><button class="btn sm" id="dAll">Erase all game data</button></div><p class="note">Each one asks first.</p>`);
 const ask=(title,clears,keeps,label,go)=>{openSheet(title,`<p><b>Clears:</b> ${clears}</p><p><b>Keeps:</b> ${keeps}</p><div class="rrow"><button class="btn pri" id="dGo">${label}</button><button class="btn" id="dNo">Cancel</button></div>`);
  $('dGo').addEventListener('click',go);$('dNo').addEventListener('click',openData)};
 $('dPrefs').addEventListener('click',()=>ask('Reset preferences?','card style and colours, sound and vibration, game speed, coaching, and how claims are shown, back to their defaults.','house rules, the game in progress, your statistics, lessons and the Score tab.','Reset preferences',()=>{resetPrefs();openSheet('Your data','<p>Preferences are back to their defaults.</p>')}));
 $('dStats').addEventListener('click',()=>ask('Reset statistics?','games, wins and hands counted, Your games, hints per day, points lost, deal statistics and your decision tallies.','the game in progress, daily deal results (a used first try stays used), lessons, graduation, preferences and the Score tab.','Reset statistics',()=>{resetStats();openSheet('Your data','<p>Statistics are cleared.</p>')}));
 $('dAll').addEventListener('click',()=>ask('Erase all game data?','everything this game keeps on this device: the game in progress, statistics, lessons, graduation, daily deal results, the Score tab, settings and house rules. This can\'t be undone.','nothing. The game starts fresh, as on first launch. It leaves one small note, with no game data in it, saying which save was erased, so a copy of the game still open in another tab or window can\'t bring it back. Close other copies of the game first if you can.','Erase everything',eraseAll))}
function resetPrefs(){for(const k of SETTING_OWNERS.device)delete S[k];S.revealSound=true;S.speed='normal';S.coaching='request';save();
 $('optCardColors').value='rb';$('optSound').checked=true;$('optSpeed').value='normal';$('optCoaching').value='request';$('optClaimShow').value='out';cardOptions();pipPrefs=devicePrefs();headPips.redraw();keepPips.redraw();headPips.sync(S.score.slice());render()}
function resetStats(){S.stats=blankStats();if(S.graduated)S.stats.graduated=1;
 if(!pnp()&&!S.dailyOn&&H&&H.record&&!H.record.result)S.stats.cur={...blankCur(),from:[-1,-1]}; /* a hand under way at 0-0: this game's start is gone, so it isn't kept (PR #160 review) */
 S.grades=blankGrades();save()}
// Erased only once the entry is verified gone (PR #153 review): if the browser refuses, nothing changes and you can try
// again. Then nothing may write it back: not this page (erased), not the Claude page's copy of the state (snapshot
// returns nothing, and start() won't take an old copy without a save), not another open tab (the storage event below).
function eraseAll(){let gone=false,unsure=false,removed=false;
 let was=null,stored=null;try{was=localStorage.getItem(GONE_KEY);const m=/"_era":"([^"]+)"/.exec(localStorage.getItem('euchre1')||'');stored=m&&m[1]}catch(e){}
 const note=[...new Set([...goneEras(),S._era,stored].filter(Boolean))].slice(-20);
 try{try{localStorage.setItem(GONE_KEY,JSON.stringify({v:1,eras:note}))}catch(e){} // best effort: the erase itself still goes ahead
  try{localStorage.removeItem('euchre1')}catch(e){try{if(was==null)localStorage.removeItem(GONE_KEY);else localStorage.setItem(GONE_KEY,was)}catch(x){try{localStorage.setItem(GONE_KEY,was??JSON.stringify({v:1,eras:goneEras().filter(x=>x!==S._era&&x!==stored)}))}catch(y){}}throw e} // refused: the note goes too, nothing changed
  removed=true;gone=localStorage.getItem('euchre1')==null}catch(e){unsure=removed}
 if(unsure){erased=true;gen++;openSheet('Your data','<p>The game asked the browser to erase its data, but couldn\'t check that it worked. It won\'t save anything more. Close the game and open it again: if your score or Stats are still there, erase again.</p>');return} // removal went through, the check threw: never claim either way
 if(!gone){openSheet('Your data',`<p>The browser didn't let the game erase its data here, so nothing was changed.</p><div class="rrow"><button class="btn pri" id="dGo">Try again</button><button class="btn" id="dNo">Back</button></div>`);$('dGo').addEventListener('click',eraseAll);$('dNo').addEventListener('click',openData);return}
 // The note must be there for the promise about other copies (PR #153 review): if writing it failed (storage full),
 // the erase has freed space, so try once more, and read it back. Without it, say what is and isn't sure.
 const noted=()=>goneEras().includes(S._era);if(!noted())try{localStorage.setItem(GONE_KEY,JSON.stringify({v:1,eras:note}))}catch(e){}
 erased=true;gen++;
 if(!noted()){openSheet('Your data','<p>The game\'s data on this device is erased, and this copy of the game won\'t save anything more. The browser didn\'t let it leave the note that stops other open copies from saving it back, so if the game is open in another tab or window, close it now. Then open the game again: if your score or Stats are there, erase again.</p>');return}
 openSheet('Your data','<p>Everything is erased. The game is restarting; if it doesn\'t, close it and open it again.</p>');try{location.reload()}catch(e){}}
// Another tab or window of the game erased it (or the site's storage was cleared): stop, write nothing back, restart.
addEventListener('storage',e=>{if(!e||erased||!(e.key===null||e.key==='euchre1'&&e.newValue==null))return;staleStop()}); // the save's own era check catches a late event too

// Coaching (#83): this device's choice of how much guidance its person gets. 'request' (the default, as before): the
// Hint button. 'auto': at each real decision the coach's suggestion is outlined and a one-line reason shown, with no
// tap; Hint still gives the numbers. 'off': no Hint button and no suggestions. A device may only take guidance away:
// whether guidance is offered at all is the table's (graduation fades it; ranked play will turn it off), and 'auto'
// never shows more than Hint would. Automatic suggestions are counted apart from hints you ask for.
const COACHING=['request','auto','off'];
const coachingOf=prefs=>COACHING.includes(prefs&&prefs.coaching)?prefs.coaching:'request';
// Why the coach's card is good, in words, from what this seat can see: its own cards and the table. Only what is true
// of this card on this trick; the numbers stay in Hint.
function playReason(p,c){
 const t=H.trump,tr=eff(c,t)===t,h=H.hands[p],L=legal(h,H.led,t);
 if(!H.trick.length){
  if(tr)return team(p)===team(H.maker)?"Your side called trump, so leading it draws out the other side's trump and keeps your winners safe.":"Leading trump against the makers cuts down the trump they can use.";
  if(c.r==='A')return 'An off-suit ace is the card most likely to win a trick, so cash it before anyone runs out of the suit.';
  if(c.r==='9'||c.r==='10')return 'Leading low keeps your stronger cards for later tricks.';
  return 'Over the simulated deals, this lead did best.'}
 const w=win(H),wp=pow(w.c,t,H.led),last=H.trick.length>=[0,1,2,3].filter(q=>q!==H.sit&&q!==H.dsit).length-1; // last to play: nobody can still beat it (a loner or a lone defender sits a seat out)
 if(pow(c,t,H.led)>wp)return tr&&H.led!==t?`You're out of ${H.led}, so trumping in ${last?'takes the trick':`beats ${cs(w.c)} for now; a player still to come could overtrump`}.`:last?`This beats ${cs(w.c)} and takes the trick.`:`This beats ${cs(w.c)} for now; a player still to come could still take the trick.`;
 if(team(w.p)===team(p))return `${w.p===(p+2)%4?'Your partner':'Your side'} is already winning with ${cs(w.c)}, so there's no need to beat it.`;
 if(L.every(x=>pow(x,t,H.led)<=wp))return eff(c,t)===H.led?`Nothing you can play beats ${cs(w.c)}, so follow with a low card.`:`Nothing you can play beats ${cs(w.c)}, so throw away a card you won't need${!tr&&h.length>=3&&h.filter(x=>x!==c&&eff(x,t)===eff(c,t)).length===0?`; it also leaves you out of ${c.s}, so you can trump that suit later`:''}.`;
 return `You could take this trick, but over the simulated deals keeping your stronger cards was worth more.`}
// The trump this seat would hold, said from its own cards: how many, and the bowers.
function trumpTxt(h,t){const n=h.filter(c=>eff(c,t)===t),rb=n.some(c=>c.r==='J'&&c.s===t),lb=n.some(c=>c.r==='J'&&c.s===mate(t));
 return `${Math.min(n.length,5)} trump${rb&&lb?', both bowers':rb?', the right bower':lb?', the left bower':''}`}
// One line of guidance for this seat's decision now, or '' when there is nothing to decide. It marks the suggestion
// the way Hint does. Called only when this device is set to automatic coaching and the table offers guidance.
// Advice never touches the game's own random numbers (#83 review): the coach's simulations run on a stream of their
// own, seeded from this decision's public identity, so asking for advice (or having it shown automatically) cannot
// change what the computer players do, and the automatic line and Hint give the same answer for the same decision.
const adviceKey=p=>[...(S.dailyOn?[`daily-${S.dailyOn.date}`,S.dailyOn.n]:[S.sid,S.hand]),p,H.record?H.record.acts.length:0,H.phase,H.trump?'t':'-',H.tricks[0]+H.tricks[1],H.trick.length,H.under?H.under.out.length:'-'].join(':');
function seeded(str){let h=2166136261;for(let i=0;i<str.length;i++){h^=str.charCodeAt(i);h=Math.imul(h,16777619)}
 return ()=>{h=h+0x6D2B79F5|0;let t=Math.imul(h^h>>>15,1|h);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
function withAdvice(p,fn){const keep=Math.random;Math.random=seeded('advice-1:'+adviceKey(p));try{return fn()}finally{Math.random=keep}}
// One evaluation per decision (#83 review): the automatic line and every Hint for the same decision read the same
// result, so a repeated Hint costs no new simulation. A new decision has a new key (every act changes it).
// One swap evaluation per hand and seat: the five cards are the hand now plus those already put face down.
function swapAdvice(p){const k=(S.dailyOn?`daily-${S.dailyOn.date}:${S.dailyOn.n}`:`${S.sid}:${S.hand}`)+':'+p;if(H.swapAdv&&H.swapAdv.k===k)return H.swapAdv.v;
 const five=[...H.hands[p],...(H.under&&H.under.p===p?H.under.out:[])],v=swapEval(five,p,{...H.record.settings,dealer:S.dealer},H.up,NBID,'swap-1:'+k,coachNeed(p));H.swapAdv={k,v};return v}
// The best pair still possible after the cards already put down, and a card to put down next (the lowest of the rest).
function swapNext(p){const a=swapAdvice(p),gone=new Set(H.under&&H.under.p===p?H.under.out.map(c=>c.id):[]),o=a.opts.find(x=>!x.keep.some(id=>gone.has(id)))||a.opts[0];
 const rest=H.hands[p].filter(c=>!o.keep.includes(c.id)).sort((x,y)=>val(x,null)-val(y,null));return {a,o,c:rest[0]||H.hands[p][0]}}
const swapTxt=(a,o,you=true)=>{const r=a.opts.find(x=>x.rule),f=x=>a.need?winPct(x.ev):fmt(x.ev),pair=x=>x.keep.map(id=>cs(byId(id))).join(' ');
 return `Over ${a.N} simulated deals of the cards ${you?'you':'it'} can't see, keeping ${pair(o)} ${a.need?'gives about':'averaged'} ${f(o)}${a.need?' chance to win the game':''}, the best of the pairs still open${r&&r!==o?`; keeping the two highest (${pair(r)}), as the computer players do, ${a.need?'gives':'averaged'} ${f(r)}`:''}.${r&&r!==o&&Math.abs(o.v-r.v)<TIE?' Close call.':''}`};
function adviceFor(p){const k=adviceKey(p);if(H.adv&&H.adv.k===k)return H.adv.v;const ph=H.phase;
 const v=withAdvice(p,()=>ph==='declare'?declareChoice(H.hands[p],p,{...H.record.settings,dealer:S.dealer},LVL.hard,H.up,!!H.under,H.trump?H:null,coachNeed(p))
  :ph==='defend'?defendChoice(p,H,S.dealer,LVL.hard,coachNeed(p)):ph==='bid1'?bid1Coach(p,H,{...S,need:coachNeed(p)}):ph==='bid2'?bid2Coach(p,S.stick&&S.dealer===p,H,{...S,need:coachNeed(p)}):ph==='play'?decidePlay(p,NPLAY,H,S.dealer,coachNeed(p)):ph==='discard'?discardEval(p,NPLAY,H,S.dealer,undefined,coachNeed(p)):null); // near the end of a game, by the chance to win (#77)
 H.adv={k,v};return v}
// With a Go alone box (not Canadian loner's own button), say what to do with it, and mark it when going alone is the
// suggestion (#83 review): the outlined bid alone would make a partnered call.
const hasBox=()=>!!S.alone&&!(H.phase==='bid1'&&canadianSeat(view)); // the prompt's Go alone box, as ask() draws it
const boxTxt=(al,bid)=>hasBox()?(al?` Check Go alone, then tap ${bid}.`:` Tap ${bid} with Go alone unchecked.`):'';
const markAlone=(go,al)=>{H.recAlone=hasBox()&&go?!!al:null};
// A loner's average assumes two defenders; with Defend alone on, one may go alone and a euchre costs 4 (as Hint says, #82).
const loneNote=()=>H.record&&H.record.settings.defendAlone?' That average assumes both defenders play; with Defend alone on, one may go alone, and a euchre then costs 4.':'';
function guideNow(p){
 const ph=H.phase,sug=x=>`Coach: ${x}`;H.recAlone=null;
 if(ph==='declare'){const b=adviceFor(p);if(!b.calls.length)return '';H.recBid=b.coach; // the same choice and numbers as Hint
  return sug(`${b.coach==='play'?'play it':b.coach==='farmer-swap'?'swap three':b.coach==='no-trump'?'call a misdeal':'call for a redeal'}. ${declareNums(b,true).replace('its team','your team')}`)}
 if(ph==='defend'){const b=adviceFor(p);H.recBid=b.v;return sug(`${b.v==='alone'?'defend alone':'defend with your partner'}. ${defendNums(b).replace('its partner','your partner').replace('its team','your team')}${Math.abs(b.vals.alone-b.vals.no)<TIE?' Close call.':''}`)}
 if(ph==='swap'){const {a,o,c}=swapNext(p);H.rec=c.id;return sug(`put ${cs(c)} face down. ${swapTxt(a,o)}`)}
 if(ph==='bid1'){const b=adviceFor(p),go=b.call,dl=S.dealer===p,h=dl?[...H.hands[p],H.up]:H.hands[p];H.recBid=go?'up':'pass';
  if(b.noAlone)return sug('pass. Under Canadian loner, as the dealer\'s partner you can order up only alone, and going alone is off.');
  markAlone(go&&!b.canadian,b.al);
  const lone=go&&b.al||b.canadian,odds=b.need?`gives your team about ${winPct(lone?b.w.alone:b.w.call)} chance to win the game, and the bar for passing is ${winPct(b.w.pass)}`:`averaged ${fmt(lone?b.ea:b.ev)} for your team, and the bar is ${fmt(b.bar)}`;
  return sug(`${go?(b.al?'go alone':dl?'pick it up':'order it up'):'pass'}. ${dl||team(S.dealer)!==team(p)?`You'd hold ${trumpTxt(h,H.up.s)}`:`You hold ${trumpTxt(h,H.up.s)}`}; ${lone?'going alone':'calling'} ${odds}.${closeBids(b,1,false).length?' Close call.':''}${go&&(b.al||b.canadian)?loneNote():''}${go&&!b.canadian?boxTxt(b.al,dl?'Pick it up':'Order it up'):''}`)}
 if(ph==='bid2'){const forced=S.stick&&S.dealer===p,b=adviceFor(p);H.recBid=b.s||'pass';const top=b.r[0];
  markAlone(!!b.s,b.al);
  const F=b.need?x=>`about ${winPct(x)} chance to win`:fmt,tv=b.need?top.w:top.ev,av=b.need?b.w.alone:b.ea;
  return sug(`${b.s?`call ${b.s}${b.al?' alone':''}`:'pass'}. Your best suit is ${top.s} (${trumpTxt(H.hands[p],top.s)}), ${b.need?'giving':'averaging'} ${F(tv)} with your partner${b.al&&av!=null?(b.as===top.s?` and ${F(av)} alone`:`; going alone is best in ${b.as}, at ${F(av)}`):''}${forced?'; stuck, you must name a suit':b.need?`, and the bar for passing is ${winPct(b.w.pass)}`:`, and the bar is ${fmt(b.bar)}`}.${closeBids(b,2,forced).length?' Close call.':''}${b.s&&b.al?loneNote():''}${b.s?boxTxt(b.al,b.s):''}`)}
 if(ph==='discard'){const h=H.hands[p],d=adviceFor(p),x=d.c,off=h.filter(c=>eff(c,H.trump)!==H.trump);H.rec=x.id; // the simulated choice, as Hint and grading (#81)
  if(d.opts[0].mis)return sug(`discard ${cs(x)}. That leaves five 9s and 10s and no trump, so you can then call a misdeal: worth more than playing this hand.${loneDiscTxt(d)}`);
  if(x!==discardChoice(h,H.trump))return sug(`discard ${cs(x)}. Over the simulated deals, keeping the other five did best${d.need?' for your chance to win the game':''}.${tieNote(d.opts,o=>cs(o.c),d.need)?' Close call.':''}${loneDiscTxt(d)}`);
  return sug(`discard ${cs(x)}. ${!off.length?'All trump, so let go of your lowest.':off.filter(c=>c.s===x.s).length===1&&x.r!=='A'?`That leaves you out of ${x.s}, so you can trump it later.`:'It is your weakest off-suit card.'}${loneDiscTxt(d)}`)}
 if(ph==='play'&&canClaimV(seatView(p))){H.recBid='claim';H.rec=null;return sug('claim the rest. Whatever the cards you can\'t see, yours win every trick left.')}
 if(ph==='play'){if(legal(H.hands[p],H.led,H.trump).length<2)return '';const d=adviceFor(p);H.rec=d.c.id;
  return sug(`play ${cs(d.c)}. ${playReason(p,d.c)}${tieNote(d.opts,o=>cs(o.c),d.need)?' Close call.':''}${d.need?` Near the end of the game this goes by your chance to win: about ${winPct(d.opts[0].ev)}.`:''}`)}
 return ''}
function autoGuide(p,n=2){H.guide='';H.choices={k:adviceKey(p),n}; // how many real choices this decision has, for counting hints too
 if(coachingOf(S)!=='auto'||!graduationHint(H.phase)||p!==view||n<2)return; // a forced action has nothing to advise
 H.guide=guideNow(p);if(!H.guide)return;
 if(S.dailyOn&&S.dailyOn.first&&!S.dailyOn.assisted){S.dailyOn.assisted=true;save()} // automatic coaching on the daily deal's first try marks it as assisted too (#95 review)
 const k=adviceKey(p);
 if(!(H.guided=H.guided||new Set()).has(k)){H.guided.add(k);if(H.phase==='swap'&&!H.swapHelp)H.swapHelp='auto';const d=statDay();d.guides=(d.guides||0)+1;if(!pnp()&&!S.dailyOn)gameCur().guides++;save()}} // counted apart from hints asked for
// Hint's outcome table for bids (#82): for each bid the coach simulated, how its deals came out for your team: euchred,
// 3 or 4 tricks, all five, and so how often it makes. The same deals as the average shown beside it, so the two always
// agree. Passing has no row: it isn't simulated (a cutoff stands in for it), so there is no chance to show for it.
const pct=(k,N)=>`${Math.round(100*k/N)}%`;
function oddsTable(rows,note){rows=rows.filter(r=>r.o&&r.o.N);if(!rows.length)return '';const N=rows[0].o.N,alone=rows.some(r=>r.o.alone),lone=!!(H&&H.record&&H.record.settings.defendAlone); // a loner may meet a lone defender (#36), which the bidding simulation doesn't play out
 return `<table class="odds"><caption class="sr">How the simulated deals came out for each bid</caption><thead><tr><th scope="col">Bid</th><th scope="col">Euchred</th><th scope="col">3–4 tricks</th><th scope="col">All 5</th><th scope="col">Makes it</th></tr></thead><tbody>`+
  rows.map(r=>`<tr><th scope="row">${r.label}</th><td>${pct(r.o.n[0],r.o.N)}</td><td>${pct(r.o.n[1],r.o.N)}</td><td>${pct(r.o.n[2],r.o.N)}</td><td><b>${pct(r.o.n[1]+r.o.n[2],r.o.N)}</b></td></tr>`).join('')+'</tbody></table>'+
  `<p class="note">Points for your team: euchred −2${alone&&lone?' (−4 if a defender goes alone)':''}, 3–4 tricks +1, all five +2${alone?' (+4 alone)':''}.${alone&&lone?' With Defend alone on, either defender may go alone against a loner. The Alone rows and averages assume they defend together, so they are the chances against a partnered defense; a lone defender, who leads and scores 4 for a euchre, is not in these deals.':''} Each row is the same ${N} simulated deals as its average, with the cards you can't see dealt at random: an estimate from the simulation, not knowledge of the real deal. Rounded to whole percents.${rows.some(r=>Number.isFinite(r.o.cap))?` The averages count at most ${rows[0].o.cap} points, the most this game still needs.`:''} ${note}</p>`}
const NOPASS='Passing has no row: it isn\'t simulated, so there is no chance to show for it.';
function coach(){coachNow()}
function coachNow(){H.recAlone=null;
 if(coachingOf(S)==='off'||!graduationHint(H.phase)||(act&&act.noHint))return;
 if(S.dailyOn&&S.dailyOn.first){S.dailyOn.assisted=true;save()} // Hint on the daily deal's first try marks it as assisted
 const ph=H.phase;let t='';countHint(ph);const shown='<p class="note">The suggestion is outlined in green.</p>';
 if(ph==='declare'){const b=adviceFor(view);H.recBid=b.coach;
  if(!b.calls.length)t='<p><b>Play it.</b></p><p class="ev">Your cards allow no house-rule call this hand.</p>';else
  t=`<p><b>${b.coach==='play'?'Play it':b.coach==='farmer-swap'?'Swap three cards':b.coach==='no-trump'?'Call a misdeal':'Call for a redeal'}.</b></p><p class="ev">${declareNums(b,true).replace('its team','your team')}${Object.values(b.vals).filter(x=>b.vals[b.coach]-x<TIE).length>1?' Close call: either choice is reasonable.':''}</p>`+shown}
 else if(ph==='defend'){const b=adviceFor(view);H.recBid=b.v;
  t=`<p><b>${b.v==='alone'?'Defend alone':'Defend with your partner'}.</b></p><p class="ev">${defendNums(b).replace('its partner','your partner').replace('its team','your team')}${Math.abs(b.vals.alone-b.vals.no)<TIE?' Close call: either choice is reasonable.':''}</p>`+shown}
 else if(ph==='swap'){const {a,o,c}=swapNext(view);H.rec=c.id;
  t=`<p><b>Put ${cs(c)} face down</b> and keep ${o.keep.map(id=>cs(byId(id))).join(' ')}.</p><p class="ev">${swapTxt(a,o)} The three you take are dealt at random from the cards you can't see.</p>${winNote(a.need)}`+shown}
 else if(ph==='bid1'){const b=adviceFor(view),go=b.call;H.recBid=go?'up':'pass';markAlone(go&&!b.canadian,b.al);const bx=go&&!b.canadian?boxTxt(b.al,S.dealer===view?'Pick it up':'Order it up'):'';
  t=`<p><b>${go?(b.al?'Go alone':S.dealer===view?'Pick it up':'Order it up'):'Pass'}.</b>${bx}</p><p class="ev">Over ${NBID} simulated deals of the cards you can't see: ${bidNums1(b)}${b.need&&!b.noAlone?winBidTxt(b,1):` The computer players call at ${fmt(TH)} or better${b.sway&&b.sway.d?` (here ${fmt(TH+b.sway.d)}, after table talk)`:''}.`}${closeTxt(b,1,false)}</p>`+
   oddsTable([{label:`${S.dealer===view?'Pick it up':'Order it up'} ${b.t}`,o:b.odds.ev},{label:`Alone ${b.t}`,o:b.odds.ea}],`${NOPASS} The ${fmt(TH)} cutoff stands in for what passing is worth.`)+winNote(b.need)+shown}
 else if(ph==='bid2'){const b=adviceFor(view);H.recBid=b.s||'pass';markAlone(!!b.s,b.al);
  t=`<p><b>${b.s?`Call ${b.s}${b.al?' alone':''}`:'Pass'}.</b>${b.s?boxTxt(b.al,b.s):''}</p><p class="ev">Average points by trump suit over ${NBID} simulated deals: ${bidNums2(b)}.${b.need?winBidTxt(b,2):''}${closeTxt(b,2,b.forced)}</p>`+
   oddsTable([...b.r.map(x=>({label:`Call ${x.s}`,o:x.odds})),...(b.alones||[]).map(x=>({label:`${x.s} alone`,o:x.odds}))],b.forced?'Stick the dealer: you must name a suit, so passing isn\'t a choice here.':NOPASS)+winNote(b.need)+shown}
 else if(ph==='discard'){const d=adviceFor(view),x=d.c;H.rec=x.id; // simulated, like a play (#81); the computer players discard by rule
  t=`<p><b>Discard ${cs(x)}.</b></p><p class="ev">${d.need?'Your team\'s chance to win the game':'Average points for your team'} by the card you put down, over ${d.N} simulated deals of the cards you can't see: ${optList(d.opts,o=>cs(o.c),d.need)}.${misTxt(d)}${loneDiscTxt(d)}${tieNote(d.opts,o=>cs(o.c),d.need)}</p>`+winNote(d.need)+shown}
 else if(ph==='play'&&canClaimV(seatView(view))){H.rec=null;H.recBid='claim';t='<p><b>Claim the rest.</b></p><p class="ev">Whatever the cards you can\'t see, yours win every trick left: lead your trumps from the top, then each other suit from the top.</p>'}
 else if(ph==='play'){const d=adviceFor(view);H.rec=d.c.id;
  t=d.N?`<p><b>Play ${cs(d.c)}.</b></p><p class="ev">${playReason(view,d.c)}</p><p class="ev">${d.need?'Your team\'s chance to win the game':'Average points for your team'} over ${d.N} layouts of the hidden cards, using only what you can see: ${optList(d.opts,o=>cs(o.c),d.need)}.${tieNote(d.opts,o=>cs(o.c),d.need)}</p>`+winNote(d.need)+shown
   :`<p><b>Play ${cs(d.c)}.</b></p><p class="ev">It is your only legal card, so there is nothing to decide.</p>`}
 openSheet('Coach',t+'<p class="note">The coach looks only at your cards and what has been played, never at anyone else\'s hand.</p>');render()} // open first: render redraws the Hint button, and the panel must remember which button opened it

/* ---------- "Report this hand": a copyable text report someone can send to the developer ---------- */
// The code line holds the whole deal so the hand can be replayed exactly (scripts/replay.js). It is only
// base64, not secret: fine for single-player, where it only spoils your own hand; online play must not offer it mid-hand.
const LTR={'♠':'S','♥':'H','♦':'D','♣':'C'};
const toL=x=>String(x).replace(/[♠♥♦♣]/g,m=>LTR[m]);
function reportCode(rec){const j=JSON.stringify(rec,(k,v)=>typeof v==='string'&&k!=='comment'&&k!=='at'?toL(v):v);return 'EUCHRE1:'+btoa(unescape(encodeURIComponent(j)))}
// the declare acts that were real choices: every seat is asked, but one with nothing to call only pressed Continue
function choiceActs(rec){const hs=rec.deal.hands.map(h=>h.map(byId)),up=byId(rec.deal.up),ok=new Set();let trump=null,swapped=false;
 rec.acts.forEach((a,i)=>{
  if(a.a==='bid'&&a.v!=='pass')trump=a.r===1?up.s:a.v.replace('-alone','');
  else if(a.a==='discard'){hs[rec.dealer].push(up);hs[rec.dealer]=hs[rec.dealer].filter(x=>x.id!==a.c)}
  else if(a.a==='swap'){hs[a.p]=hs[a.p].filter(x=>x.id!==a.c);if(hs[a.p].length===2&&rec.deal.kitty)hs[a.p].push(...rec.deal.kitty.map(byId))}
  else if(a.a==='declare'){if(a.v!=='play'||declareCalls(hs[a.p],rec.settings,swapped&&a.v!=='farmer-swap',a.after?trump:null).length)ok.add(i);if(a.v==='farmer-swap')swapped=true}});
 return ok}
function reportText(rec,comment){
 const on=b=>b?'on':'off',st=rec.settings,could=choiceActs(rec),bids=rec.acts.filter((a,i)=>a.a==='bid'||a.a==='defend'||a.a==='declare'&&could.has(i)),plays=rec.acts.filter(a=>a.a==='play');
 const bidTxt=a=>a.a==='defend'?(a.v==='alone'?'defended alone':'defended with partner'):a.v==='farmer-swap'?"farmer's hand, swaps three":CALL_NAME[a.v]?CALL_NAME[a.v]:a.v==='play'?'plays on':a.v==='pass'?'pass':a.v==='up'?'order up':a.v==='up-alone'?'order up alone':`${a.v.replace('-alone',' alone')}`;
 const r=rec.result||{},cur=H&&H.record===rec,n=4-((r.trump?r.alone:cur&&H.alone)?1:0)-((r.trump?r.defAlone!=null:cur&&H.dsit>=0)?1:0),tricks=[];for(let i=0;i<plays.length;i+=n)tricks.push(plays.slice(i,i+n).map(a=>`${name(a.p)} ${a.c}`).join(', '));
 return ['Euchre hand report',`When: ${rec.at}`,comment?`Comment: ${comment}`:'Comment: (none)',
  `Settings: stick the dealer ${on(st.stick)}, going alone ${on(st.alone)}, Canadian loner ${on(st.canadian)}, opponents ${st.diff}, game to ${st.target||10}, table talk ${on(st.tableTalk)}, ace no face ${on(st.aceNoFace)}, farmer's hand ${farmerForm(st)}, no ace no face no trump ${on(st.noTrump)}, defend alone ${on(st.defendAlone)}, claim the rest ${on(st.claim)}`,
  `Dealer: ${name(rec.dealer)}. Up card: ${rec.deal.up}.`,
  `Bids: ${bids.map(a=>`${name(a.p)} ${bidTxt(a)}`).join('; ')||'none yet'}`,
  ...tricks.map((t,i)=>`Trick ${i+1}: ${t}`),
  ...rec.acts.filter(a=>a.a==='claim').map(a=>`Claim: ${name(a.p)} claimed the rest at trick ${Math.floor(rec.acts.slice(0,rec.acts.indexOf(a)).filter(x=>x.a==='play').length/n)+1}.`),
  r.redeal?(r.call?`Result: ${name(r.p)} called ${CALL_NAME[r.call]||r.call}; same dealer redeals.`:'Result: nobody called; redeal.'):r.trump?`Result: ${name(r.maker)} called ${r.trump}${r.alone?' alone':''}${r.defAlone!=null?`, ${name(r.defAlone)} defended alone`:''}; tricks us ${r.tricks[0]}, them ${r.tricks[1]}; ${r.who===0?'us':'them'} +${r.pts}.`:'Result: hand in progress.',
  statsLine(statsSummary()),
  reportCode({...rec,comment,stats:statsSummary()})].join('\n')}
function openReport(){
 const cur=H.record&&H.record.acts.length&&(!pnp()||H.phase==='done')?H.record:null,rec=cur||lastRecord;if(!rec)return; // pass-and-play: finished hands only, since a report reveals every hand
 openSheet(cur?(H.phase==='done'?'Report this hand':'Report this hand so far'):'Report last hand',
  `<p class="note">Makes a text report of this hand: the cards, every bid and play, your settings and your comment. Copy it and send it to whoever asked you to test. Nothing is sent automatically.</p>
   <label class="rl" for="repC">What looked wrong? (optional)</label>
   <textarea id="repC" rows="3" placeholder="For example: my partner should have trumped trick 2"></textarea>
   <div class="rrow"><button class="btn pri" id="repCopy">Copy report</button><span id="repSt" class="note" aria-live="polite"></span></div>
   <textarea id="repT" rows="8" readonly aria-label="Report text"></textarea>
   <p class="note">If Copy doesn't work, press and hold the text above, choose Select All, then Copy.</p>`);
 const upd=()=>{$('repT').value=reportText(rec,$('repC').value.trim())};upd();
 $('repC').addEventListener('input',upd);
 $('repCopy').addEventListener('click',async()=>{upd();try{await navigator.clipboard.writeText($('repT').value);$('repSt').textContent='Copied.'}catch(e){$('repT').focus();$('repT').select();$('repSt').textContent="Couldn't copy here. The text is selected: copy it from the box."}})}

/* ---------- deal check ---------- */
const CHEF='https://gchq.github.io/CyberChef/#recipe=SHA2%28%27256%27%2C64%2C160%29'; // SHA-256 of the Input, run in the browser; never carries the key
// The Deal button next to "You": the code while the hand is on (neutral), then the result of both checks. Text, not only colour.
const DEAL_BTN={verified:['ok','<span aria-hidden="true">✓</span> Deal verified','Deal verified: the revealed key matches the deal code and deals exactly the cards that were dealt. Open the deal check.'],
 failed:['bad','<span aria-hidden="true">✗</span> Deal check failed','Deal check failed: one or both checks failed. Open the deal check for details.'],
 unavailable:['bad','Deal not checked',"Deal not checked: this deal's proof isn't available, so it can't be checked. Open the deal check."]};
function drawDealBtn(code,st){const e=$('dealc'),c8=typeof code==='string'?code.slice(0,8):'',b=DEAL_BTN[st]||(!c8?DEAL_BTN.unavailable:null); // no code to show: never neutral, never green
 e.className='dealc'+(b?' '+b[0]:'');e.innerHTML=b?b[1]:`Deal ${c8}`;
 e.setAttribute('aria-label',b?b[2]:`Deal ${c8}: deal check. The key is revealed and checked when the hand ends.`)}
function openDeal(){
 // this hand: pending, revealed, or over with its proof unavailable. The last hand's reveal shows only while this one is on.
 const cur=H.record,ck=checkFair(cur),on=!ck,lck=on&&lastRecord&&lastRecord!==cur?checkFair(lastRecord):null,
  show=ck&&!ck.unavailable?cur:lck&&!lck.unavailable?lastRecord:null,sck=show===cur?ck:lck,done=!on,
  curCode=cur&&cur.fair&&isStr(cur.fair.code)&&cur.fair.code?cur.fair.code:null;
 const row=(k,v)=>`<div class="dk"><span>${k}</span><code>${esc(String(v))}</code></div>`,cp=(id,t)=>`<button class="btn sm" id="${id}">${t}</button>`,copies=[];
 let html=`<p class="note">Each deck is shuffled from a secret key before anyone bids. The deal code is the key's SHA-256 fingerprint, shown from the start of the hand. The key is revealed when the hand ends, so anyone can check that it matches the code and produces exactly the cards that were dealt.</p>`;
 if(on){html+=`<h3 class="dh3">This hand</h3>`+(curCode?`${row('Deal code',curCode)}<p class="note">The key stays hidden until the hand ends.</p><div class="dkb">${cp('dkC0','Copy deal code')}</div>`:`<p class="bad">This hand's deal code is missing, so this deal can't be checked.</p>`);if(curCode)copies.push(['dkC0',curCode,'Deal code'])}
 else if(ck.unavailable)html+=`<h3 class="dh3">This hand</h3><p class="bad">Deal not checked: this hand's proof isn't available, so it can't be checked. Nothing here is shown as verified.</p>`;
 if(show){const f=show.fair,code=isStr(f.code)&&f.code?f.code:null,ok1=sck.code,ok2=sck.deal;copies.push(['dkK',f.key,'Key']);if(code)copies.push(['dkC1',code,'Deal code']);
  html+=`<h3 class="dh3">${done?'This hand':'Last hand'}: revealed</h3>${row('Deal code',code||'missing')}${row('Key',f.key)}${row('Shuffle ID',f.id)}${row('Hand number',String(f.hand))}${show.engine>=3&&Array.isArray(show.deal.kitty)?row('Left after the deal',show.deal.kitty.join(' ')):''}
   <p class="${ok1&&ok2?'ok':'bad'}">${ok1?'✓ The key matches the deal code.':'✗ The key does NOT match the deal code.'}<br>${ok2?`✓ The key produces exactly the cards that were dealt${show.engine>=3?', the up card and the three left after the deal':''}.`:`✗ The key does NOT produce the cards that were dealt${show.engine>=3?' (with the three left after the deal)':''}.`}</p>
   <h3 class="dh3">Check it yourself</h3>
   <p class="note">Copy the revealed key, paste it into the SHA-256 tool's Input box, and compare the Output with the deal code. The output must match exactly. Paste the key as plain text, with no spaces or new line.</p>
   <div class="dkb">${cp('dkK','Copy key')}${code?cp('dkC1','Copy deal code'):''}<a class="btn sm" href="${CHEF}" target="_blank" rel="noopener noreferrer">Open SHA-256 tool</a></div>
   <p class="note">The tool is CyberChef, an open-source project from GCHQ that runs in your browser; the game never sends it the key. A matching code proves the key was fixed before the hand. Checking the cards themselves takes the shuffle method in the game's docs (fair-deals.md), with a checker anyone can run.</p>
   <p class="note">What this doesn't prove: how the key was chosen. It shows the deal wasn't changed after its code was shown.</p>`}
 html+='<p class="note" id="dkSt" role="status"></p>';
 openSheet('Deal check',html);
 for(const [id,v,what] of copies)$(id).addEventListener('click',async()=>{try{await navigator.clipboard.writeText(v);$('dkSt').textContent=`${what} copied.`}catch(e){$('dkSt').textContent=`Couldn't copy here. Press and hold the ${what.toLowerCase()} above to copy it.`}})}

/* ---------- why panel ---------- */
// Closing a panel returns focus to the button that opened it. Buttons are redrawn while a panel is open,
// so also remember how to find the redrawn one.
let sheetFrom=null,sheetSel=null;
function openSheet(title,html){if($('sheet').hidden){const e=document.activeElement;sheetFrom=e;sheetSel=e&&(e.id?'#'+e.id:e.dataset&&e.dataset.t?`#tools [data-t="${e.dataset.t}"]`:e.dataset&&e.dataset.li?`#ctr [data-li="${e.dataset.li}"]`:e.dataset&&e.dataset.k?`#keeper [data-k="${e.dataset.k}"]`:null)}$('shT').textContent=title;$('shB').innerHTML=html;$('sheet').hidden=false;$('shX').focus();routeSync()}
function closeSheet(){hold('modal',false);if($('sheet').hidden)return;$('sheet').hidden=true;const e=sheetFrom&&document.contains(sheetFrom)?sheetFrom:sheetSel&&document.querySelector(sheetSel);if(e)e.focus();sheetFrom=sheetSel=null;routeSync()}
/* ---------- points lost: your own decisions, judged from what you could see at the time ---------- */
// Near the end of a game (#77) the best card is the one with the best chance to win, and every figure is a win chance
// shown as points at this score (asPts), so the gap and the 0.1 tie stay in points.
function myPlay(p,id){
 const d=adviceFor(p),need=d.need||null,n=H.tricks[0]+H.tricks[1]+1,P=x=>asPts(x,need); // the same cached evaluation as Hint and the automatic line, on the coach's own stream: following Hint is never a miss and grading draws none of the game's random numbers (PR #113 review)
 if(!d.N)return H.mine.push(decRec(p,{p,k:'play',n,card:id,forced:true},0));
 const me=d.opts.find(o=>o.c.id===id),best=d.opts[0];
 H.mine.push(decRec(p,{p,k:'play',n,card:id,best:best.c.id,gap:Math.max(0,P(best.ev-me.ev)),se:P(me.se),opts:d.opts.map(o=>[o.c.id,P(o.ev),P(o.se)]),...(need?{need}:{})},d.N))}
// Your discard (#81): the same evaluation as Hint's, so a discard Hint suggested is never graded a miss.
function myDiscard(p,id){const d=adviceFor(p),me=d.opts.find(o=>o.c.id===id),best=d.opts[0],need=d.need||null,P=x=>asPts(x,need);
 H.mine.push(decRec(p,{p,k:'discard',card:id,best:best.c.id,gap:Math.max(0,P(best.ev-me.ev)),se:P(me.se),opts:d.opts.map(o=>[o.c.id,P(o.ev),P(o.se)]),note:(misTxt(d)+loneDiscTxt(d)).trim(),...(need?{need}:{})},d.N))}
// How much a bid choice cost, against the coach's choice. Each option has a value: a call is its simulated average
// points, alone or partnered; passing is worth the calling cutoff (TH), since that is the line the coach calls at.
// size = value of the coach's choice minus value of yours (never below 0); close = size under 0.1.
function bidGrade(vals,coach,choice){const size=Math.max(0,(vals[coach]??0)-(vals[choice]??0));return {size,close:size<TIE}}
// A bid's options and what each is worth, as grading judges them: a call is its simulated average, passing is the
// calling cutoff (with table talk, the bar moved by the faces shown), and a stuck dealer can't pass.
// Near the end of a game (b.need, #77) each is its chance to win the game, passing at the cutoff priced at this score
// (passWin), all as points at this score (asPts), so the grade's sizes and its 0.1 tie stay in points.
function bidVals(b,r,forced){const vals={},n=b.need;
 if(n){if(!forced&&b.w.pass!=null)vals.pass=asPts(b.w.pass,n);
  if(r===1){if(!b.canadian)vals.up=asPts(b.w.call,n);if(b.ea!=null)vals['up-alone']=asPts(winOf(b.odds.ea,n),n)}
  else{for(const o of b.r)vals[o.s]=asPts(o.w,n);for(const o of b.alones||[])vals[o.s+'-alone']=asPts(o.w,n)}
  return vals}
 if(!forced)vals.pass=TH+(b.sway?b.sway.d:0);
 if(r===1){if(!b.canadian)vals.up=b.ev;if(b.ea!=null)vals['up-alone']=b.ea}
 else{for(const o of b.r)vals[o.s]=o.ev;for(const o of b.alones||[])vals[o.s+'-alone']=o.ea}
 return vals}
const coachBidOf=(b,r)=>r===1?(b.call?(b.al?'up-alone':'up'):'pass'):(b.s?b.s+(b.al?'-alone':''):'pass');
// The other bids that grade within 0.1 points of the coach's suggestion, so Hint calls only those a fine choice: the
// suggestion is the baseline, lone and partnered calls and passing all count, measured exactly as the grade measures
// them (PR #107 review).
function closeBids(b,r,forced){const v=bidVals(b,r,forced),x=v[coachBidOf(b,r)];return x==null?[]:Object.keys(v).filter(k=>k!==coachBidOf(b,r)&&x-v[k]<TIE)}
const bidLabel=k=>k==='pass'?'passing (worth the cutoff; it isn\'t simulated)':k==='up'?(S.dealer===view?'picking it up':'ordering it up'):k==='up-alone'?'going alone':/-alone$/.test(k)?`${k.replace('-alone','')} alone`:`${k} with your partner`;
const closeTxt=(b,r,forced)=>{const a=closeBids(b,r,forced);return a.length?` Close call: ${andList(a.map(bidLabel))} ${a.length>1?'are':'is'} within ${TIE} points${b.need?' at this score':''} of the suggestion, so ${a.length>1?'they are':'it is'} also a fine choice.`:''};
// How sure a bid's gap is (#81): the standard error of the coach's choice minus yours, on the same deals; against a pass
// (a fixed cutoff), the standard error of the simulated call alone. null when a figure has no deals behind it.
function bidOdds(b,r,k){if(r===1)return k==='up'?b.odds&&b.odds.ev:k==='up-alone'?b.odds&&b.odds.ea:null;
 const a=/-alone$/.test(k),s=k.replace('-alone','');return a?((b.alones||[]).find(x=>x.s===s)||{}).odds:(b.r.find(x=>x.s===s)||{}).odds}
function bidSE(b,r,coach,choice){if(coach===choice)return 0;const A=coach==='pass'?null:bidOdds(b,r,coach),B=choice==='pass'?null:bidOdds(b,r,choice),n=b.need,W=v=>v&&n?v.map(u=>asPts(winAfter(u,n),n)):v,va=W(A&&A.v),vb=W(B&&B.v); // by win chance near the end (#77), in points at this score
 return va&&vb?pairSE(va,vb):va&&choice==='pass'?meanSE(va):vb&&coach==='pass'?meanSE(vb):null}
function myBid(p,r,choice,forced){
 const b=adviceFor(p),coach=coachBidOf(b,r),vals=bidVals(b,r,forced);
 let extra='';
 if(vals[choice]==null&&/-alone$/.test(choice)){ // going alone where the coach didn't weigh it: simulate that too (round 1's choice is 'up-alone', so trump is the up card's suit)
  const t=r===1?H.up.s:choice.replace('-alone',''),c=cfg(p),ex=outOf(H,p),o={};vals[choice]=sameDeals(`coach-deals-${r}:`+adviceKey(p),()=>r===1?simBidX(H.hands[p],p,S.dealer,H.up,t,true,1,c.bn,S.pointsNeeded,ex,o):simBidX(H.hands[p],p,S.dealer,H.up,t,true,2,c.bn,Infinity,ex,o));if(b.need)vals[choice]=asPts(winOf(o,b.need),b.need); // near the end, by win chance (#77) // a swapper's face-down cards stay out; the coach now weighs every lone call it allows, so this is only a guard, on the same deals and none of the game's random numbers
  extra=b.need?` ${t} alone: about ${winPct(winOf(o,b.need))} chance to win.`:` ${t} alone averaged ${fmt(vals[choice])}.`}
 const {size,close}=bidGrade(vals,coach,choice),only=r===1&&legalBids1(p).length===1; // e.g. Canadian with going alone off: the dealer's partner can only pass, which is no decision (PR #105 review); a stuck dealer still picks a suit
 const alts=Object.keys(vals).map(k=>{const o=k==='pass'?null:bidOdds(b,r,k);return [k,vals[k],k===coach?0:bidSE(b,r,coach,k),k==='pass'?'cutoff':o&&o.v?'sim':'guard']}); // every legal bid with its value, its gap's uncertainty against the coach's choice, and whether it was simulated (PR #108 review)
 H.mine.push(decRec(p,{p,k:'bid',r,choice,coach,size,close,alts,...(b.need?{need:b.need}:{}),nums:((r===1?bidNums1(b):`Average points by trump suit: ${bidNums2(b)}.`)+(b.need&&!b.noAlone?winBidTxt(b,r):'')+extra).replace('its team','your team'),forced,...(only?{only:true}:{}),se:only?0:bidSE(b,r,coach,choice),cut:choice!==coach&&(choice==='pass'||coach==='pass')},only?0:NBID))}
// A person's house-rule call before bidding, judged like a bid: the coach plays on when that averages 0 or better.
function myDeclare(p,choice){const b=adviceFor(p);if(!b||!b.calls||!b.calls.length)return; // the same evaluation as Hint (#77): by win chance near the end, misses in points // nothing to choose
 const {size,close}=bidGrade(b.vals,b.coach,choice);H.mine.push(decRec(p,{p,k:'declare',post:!!H.trump,choice,coach:b.coach,size,close,...(b.need?{need:b.need}:{}),se:b.ses?b.ses[choice]??0:null,alts:Object.entries(b.vals).map(([k,v])=>[k,v,b.ses?b.ses[k]:null,k==='play'||k==='farmer-swap'?'sim':'fixed']),nums:declareNums(b,true).replace('its team','your team')},b.N))}
function myDefend(p,choice){const b=adviceFor(p),{size,close}=bidGrade(b.vals,b.v,choice);
 H.mine.push(decRec(p,{p,k:'defend',choice,coach:b.v,size,close,...(b.need?{need:b.need}:{}),se:b.ses?b.ses[choice]??0:null,alts:Object.entries(b.vals).map(([k,v])=>[k,v,b.ses?b.ses[k]:null,'sim']),nums:defendNums(b).replace('its partner','your partner').replace('its team','your team')},b.N))}
// Your farmer's swap (#81), graded once, after the third card goes down: the pair you kept against the coach's best
// pair, on the same evaluation as Hint. Help: Hint or automatic coaching on any of the three picks.
function mySwap(p,kept){const a=swapAdvice(p),best=a.opts[0],me=a.opts.find(o=>o.keep.length===kept.length&&o.keep.every(id=>kept.includes(id)));if(!me)return;
 const size=Math.max(0,best.v-me.v),pair=x=>x.keep.map(id=>cs(byId(id))).join(' ');
 const m=decRec(p,{p,k:'swap',choice:pair(me),coach:pair(best),size,close:size<TIE,...(a.need?{need:a.need}:{}),se:me.se,alts:a.opts.map(o=>[o.keep.join(' '),o.v,o.se,'sim']),nums:swapTxt(a,best).replace(', the best of the pairs still open',', the best pair')},a.N);
 m.help=H.swapHelp||null;H.mine.push(m)} // H.swapHelp: Hint (or else automatic coaching) on any of the three picks; one swap a hand
const defendWord=v=>v==='alone'?'defend alone':'defend with your partner';
const bidWord=v=>v==='farmer-swap'?"swap three (farmer's hand)":CALL_NAME[v]?`call ${CALL_NAME[v]}`:v==='play'?'play the hand':v==='pass'?'pass':v==='up'?'order it up':v==='up-alone'?'order it up alone':v.replace('-alone',' alone');
const myCost=()=>(H.mine||[]).filter(m=>m.k==='play'&&!m.forced).reduce((a,m)=>a+(m.gap>=TIE?m.gap:0),0);
// Decision records, version 2 (#81 part 2). Each of your judged decisions (H.mine) also carries, read when you decided
// and only from what your seat could see: v (the record version), ph (the phase), score (your team's, then theirs),
// target (points to win), N (simulated deals behind the verdict; 0 for an only legal card or bid, which also has
// only:true), obj (what the verdict
// measures: 'points', the average for this hand), cat (one category per decision: calling, discard, leading,
// following or defense: every card your side plays against the other side's trump is defense), late (either team
// within MATCH_END of winning: a points verdict there may differ from the best play for the game) and help ('hint'
// after a Hint tap, 'auto' after an automatic coaching line, otherwise null). A bid also has cut when the verdict
// compares a call with passing, whose value is the calling cutoff, not a simulated average. The hand's rules are in
// its record (H.record.settings). An entry without v is version 1: it stays readable and is never filled in later.
const DREC=2;
// When a hand ends (played out or redealt), its record keeps your judged decisions (#81): the version-2 entries without
// their wording, figures exact, so the hand report and the replay script can show the grade the app stored,
// with how sure each gap is (se). In pass-and-play they are every person's, as Hand review already shows them.
function keepDecisions(){if(!H.record)return;H.record.graded=pnp()?'pnp':S.dailyOn?'daily':'solo'; // who was graded, as decided when the hand was played (PR #108 review)
 const M=(H.mine||[]).filter(m=>m.v===DREC);if(M.length)H.record.decisions=M.map(({nums,note,...m})=>JSON.parse(JSON.stringify(m)))} // figures kept exact: a verdict must read the same later (PR #108 review)
function decCat(p,k){if(k==='bid'||k==='declare')return 'calling';if(k==='discard'||k==='swap')return 'discard';if(k==='defend')return 'defense';
 return H.maker>=0&&team(H.maker)!==team(p)?'defense':H.trick.length?'following':'leading'}
function decRec(p,m,N){const t=team(p),T=gameTarget(),key=adviceKey(p),sc=[S.score[t],S.score[1-t]];
 return Object.assign(m,{v:DREC,ai:H.record?H.record.acts.length:null,ph:H.phase,score:sc,target:T,N,obj:m.need?'win':'points',...(m.need?{pw:pointWorth(m.need)}:{}),cat:decCat(p,m.k),late:Math.max(...sc)>=T-MATCH_END, // ai: the index its action gets in the record (PR #108 review)
  help:H.hinted&&H.hinted.has(key)?'hint':H.guided&&H.guided.has(key)?'auto':null})}
// Your decision tallies (#81 part 2), saved apart from any one hand (S.grades): single-player games only (not
// pass-and-play and not the daily deal; Learn drills aren't hands), each hand once, and only decisions made without
// help. An only legal card or bid isn't a decision and isn't counted. A farmer's-hand swap is graded (#81) and counts
// as a discard; a hand that is redealt is tallied when it ends (#81), so its bids and house-rule calls count too. For each category: n decisions, miss (worse than the
// coach's choice by 0.1 points or more; closer than that is a tie) and lost (the points of those misses, but not for a
// bid against a pass, whose value is a cutoff). late counts the end-of-game decisions again, on their own: never add it
// to the categories. Version 1 records only; a save from before tallies starts at zero (since: the day it started).
const GRADES_V=1,GRADE_CATS=['calling','discard','leading','following','defense'],blankGrades=()=>({v:GRADES_V,since:dayKey(),cats:{},late:{n:0,miss:0}});
// A saved tally is used only if it is exactly the shape tallyGrades writes (PR #105 review); anything else, from a
// damaged save or another version, starts again at zero rather than half-used.
const calDate=x=>{if(typeof x!=='string'||!/^\d{4}-\d\d-\d\d$/.test(x))return false;const [y,m,d]=x.split('-').map(Number),t=new Date(y,m-1,d);return t.getFullYear()===y&&t.getMonth()===m-1&&t.getDate()===d}; // a real calendar day (PR #105 review)
const plainObj=o=>o!==null&&typeof o==='object'&&!Array.isArray(o),okCount=(x,int=true)=>typeof x==='number'&&Number.isFinite(x)&&x>=0&&(!int||Number.isInteger(x));
function cleanGrades(g){
 if(!plainObj(g)||g.v!==GRADES_V||!calDate(g.since)||!plainObj(g.cats)||!plainObj(g.late)||!okCount(g.late.n)||!okCount(g.late.miss)||g.late.miss>g.late.n)return blankGrades();
 for(const k of Object.keys(g.cats)){const c=g.cats[k];if(!GRADE_CATS.includes(k)||!plainObj(c)||!okCount(c.n)||!okCount(c.miss)||c.miss>c.n||!okCount(c.lost,false))return blankGrades()}
 return g}
// Worked on a copy and saved only when complete, so a problem here can never leave a half-counted tally or stop the hand
// from finishing.
function tallyGrades(M=H.mine||[]){if(H.tallied)return;H.tallied=true;
 try{const G=JSON.parse(JSON.stringify(cleanGrades(S.grades)));
  for(const m of M){if(m.v!==DREC||m.help||m.only||m.forced&&m.k==='play'||!GRADE_CATS.includes(m.cat))continue;
   const gap=m.k==='play'||m.k==='discard'?m.gap:m.size,miss=gap>=TIE,c=G.cats[m.cat]||(G.cats[m.cat]={n:0,miss:0,lost:0});
   c.n++;if(miss){c.miss++;if(!m.cut)c.lost=Math.round((c.lost+gap)*1000)/1000}
   if(m.late){G.late.n++;if(miss)G.late.miss++}}
  S.grades=G}catch(e){S.grades=cleanGrades(S.grades)}}
// One of your decisions, judged: used by the replay (one step) and the summary list.
const mineItem=m=>{
  const who=pnp()?`${name(m.p)}, `:'';
  if(m.k==='swap'){const same=m.choice===m.coach;return `<li class="${same||m.close?'':'f'}"><div class="a">${who}${pnp()?'f':'F'}armer's hand: ${pnp()?'kept':'you kept'} ${esc(m.choice)}</div><div>${same?'✓ The best pair.':m.close?`✓ About the same as the best pair (${esc(m.coach)}).`:`Keeping ${esc(m.coach)} was better by ${m.size.toFixed(1)} points.`}</div><div class="ev">${esc(m.nums)}</div></li>`}
  if(m.k==='defend'){const same=m.choice===m.coach;return `<li class="${same||m.close?'':'f'}"><div class="a">${who}${pnp()?'a':'A'}gainst the loner: ${pnp()?'chose':'you chose'} to ${esc(defendWord(m.choice))}</div><div>${same?'✓ Same as the coach.':m.close?`Close call: the coach would ${esc(defendWord(m.coach))}, but your choice is within ${TIE} points of it, so either is reasonable.`:`The coach would ${esc(defendWord(m.coach))}.`}</div><div class="ev">${esc(m.nums)}${m.late&&m.obj==='points'?' Judged by points for this hand.':''}</div></li>`}
  if(m.k==='bid'||m.k==='declare'){const same=m.choice===m.coach;return `<li class="${same||m.close?'':'f'}"><div class="a">${who}${m.k==='declare'?(m.post?`${pnp()?'b':'B'}efore the first lead`:`${pnp()?'b':'B'}efore bidding`):`${pnp()?'b':'B'}id, round ${m.r}`}: ${pnp()?'chose':'you chose'} ${esc(bidWord(m.choice))}</div><div>${same?'✓ Same as the coach.':m.close?`Close call: the coach would ${esc(bidWord(m.coach))}, but your choice is within ${TIE} points of it, so either is reasonable.`:`The coach would ${esc(bidWord(m.coach))}.`}</div><div class="ev">${esc(m.nums)}${m.k==='declare'&&m.late&&m.obj==='points'?' Judged by points for this hand.':''}</div></li>`}
  if(m.k==='discard'){const ok=m.gap<TIE;return `<li class="${ok?'':'f'}"><div class="a">${who}${pnp()?'d':'D'}iscard: ${pnp()?'put down':'you put down'} ${esc(m.card)}</div><div>${m.card===m.best?'✓ The best discard.':ok?`✓ About the same as the best discard (${esc(m.best)}).`:`Putting down ${esc(m.best)} was better by ${m.gap.toFixed(1)} points.`}</div><div class="ev">${m.opts.map(o=>`${esc(o[0])} ${fmt(o[1])}`).join(', ')}.${m.note?` ${esc(m.note)}`:''}</div></li>`}
  if(m.forced)return `<li><div class="a">${who}${pnp()?'t':'T'}rick ${m.n}: ${esc(m.card)}</div><div>${pnp()?'Only':'Your only'} legal card.</div></li>`;
  const ok=m.gap<TIE;return `<li class="${ok?'':'f'}"><div class="a">${who}${pnp()?'t':'T'}rick ${m.n}: ${pnp()?'played':'you played'} ${esc(m.card)}</div><div>${m.card===m.best?'✓ The best play.':ok?`✓ About the same as the best play (${esc(m.best)}).`:`${esc(m.best)} was better by ${m.gap.toFixed(1)} points.`}</div><div class="ev">${esc(optList(m.opts.map(([id,ev])=>({id,ev})),o=>o.id))}</div></li>`};
function mineHtml(){
 const M=H.mine||[];if(!M.length)return '';
 const cost=myCost();
 const costs=pnp()?humans().map((h,p)=>h?`${name(p)} ${(M.filter(m=>m.p===p&&m.k==='play'&&!m.forced).reduce((a,m)=>a+(m.gap>=TIE?m.gap:0),0)).toFixed(1)}`:null).filter(Boolean).join(', '):'';
 return `<h3 class="dh3">${pnp()?'Players\' decisions':'Your decisions'}</h3><p class="note">${pnp()?`Points lost to plays this hand: ${costs}.`:cost>=TIE?`Your plays cost about ${cost.toFixed(1)} expected points this hand.`:'Every play was the best one, or within 0.1 points of it.'} Each is judged from what you could see at the time, by the same 300-deal simulation as Hint. Points lost only count gaps of 0.1 or more.${M.some(m=>m.need)?' Near the end of a game the best choice is the one with the best chance to win the game, as the coach suggested it; a gap there is that chance lost, shown in points at that score (divided by what one point was worth then).':''}</p>`}

/* ---------- hand review: a forward, step-by-step replay of the finished hand (#10) ---------- */
// Built after the hand from the record (deal, every bid, discard and play in order), the computer players' log
// and your judged decisions. Each step shows every hand as it was right after that action.
const byId=id=>ALL.find(c=>c.id===id);
function replaySteps(rec=H.record,log=H.log,mine=H.mine||[]){
 const hands=rec.deal.hands.map(h=>h.map(byId)),up=byId(rec.deal.up),d=rec.dealer,r=rec.result||{},trump=r.trump;
 const snap=()=>hands.map(h=>h.map(c=>c.id)),steps=[];
 let swapped=false,claimed=false,li=0,mi=0,trick=[],n=0,tr=[0,0],sit=-1,dsit=-1,ctx={trump:null,maker:-1,alone:false,down:null};const used=new Set();
 const logFor=p=>{for(let i=li;i<log.length;i++)if(log[i].p===p&&!used.has(i)){used.add(i);li=i+1;return log[i]}return null};
 const mineFor=(p,k)=>{for(let i=mi;i<mine.length;i++)if(mine[i].p===p&&mine[i].k===k){mi=i+1;return mine[i]}return null};
 const faces=rec.faces||null,fev=rec.faceEvents||[],flog=rec.faceLog||null;let facesOn=!!flog; // older records: shown from the first card played
 // the faces showing during action i: the faces as play began, plus every pick made before that action
 const facesAt=i=>{if(flog){let f=null;for(const e of flog)if(e.at<=i)f=e.faces;return f&&f.some(Boolean)?f.map(x=>x&&{...x}):null}if(!faces)return null;const f=faces.map(x=>x&&{...x});for(const e of fev)if(e.at<=i)f[e.p]=e.face?{face:e.face,bluff:false,chosen:true}:null;return f};
 steps.push({ctx,kind:'deal',title:`${name(d)} ${verb(d,'deal','deals')}`,text:`The ${cs(up)} is turned up.`,hands:snap(),trick:[],up:up.id,tricks:[0,0],sit,dsit});
 for(const a of rec.acts){
  // a seat asked before bidding or the first lead with nothing to call isn't a step (every seat is asked, #33 review)
  const could=a.a==='declare'?declareCalls(hands[a.p],rec.settings,swapped&&a.v!=='farmer-swap',a.after?ctx.trump:null):null;
  if(a.a==='declare'&&a.v==='farmer-swap')swapped=true;
  if(a.a==='declare'&&a.v==='play'&&!could.length)continue;
  const human=isHumanAt(a.p),quiet=a.a==='declare'&&a.v==='play'||a.a==='play'&&claimed,L=human||quiet||a.a==='swap'?null:logFor(a.p),M=human&&!(a.a==='play'&&claimed)&&a.a!=='claim'&&(a.a!=='swap'||hands[a.p].length===3)?mineFor(a.p,a.a):null; /* a swap is graded once, on its third card (PR #155 review) */ // a person's discard is judged (#81) and has no log; a computer player playing on logs nothing
  let title,text='',hi=null;
  if(a.a==='swap'){const c=byId(a.c);hands[a.p]=hands[a.p].filter(x=>x.id!==a.c);hi=a.c;title=`${name(a.p)} ${verb(a.p,'put','puts')} a card face down`;text=`Put the ${cs(c)} face down.`;
   if(hands[a.p].length===2&&rec.deal.kitty){hands[a.p].push(...rec.deal.kitty.map(byId));text+=` Took ${rec.deal.kitty.map(id=>cs(byId(id))).join(' ')}.`}}
  else if(a.a==='declare'){title=`${name(a.p)}: ${bidWord(a.v)}`;text=quiet?(human?'':`Could have called ${CALL_NAME[could[0]]} and played on.`):a.v==='farmer-swap'?`Held ${hands[a.p].map(c=>cs(c)).join(' ')}.`:`Showed ${hands[a.p].map(c=>cs(c)).join(' ')}.`}
  else if(a.a==='claim'){claimed=true;title=`${name(a.p)} ${verb(a.p,'claim','claims')} the rest`;text=`Every card left in ${isHumanAt(a.p)&&!pnp()?'your':'their'} hand wins its trick, so the rest play out by themselves.`}
  else if(a.a==='defend'){title=`${name(a.p)}: ${a.v==='alone'?verb(a.p,'defend alone','defends alone'):verb(a.p,'defend','defends')+' with '+(isHumanAt(a.p)&&!pnp()?'your':'their')+' partner'}`;if(a.v==='alone')dsit=(a.p+2)%4}
  else if(a.a==='bid'){title=`${name(a.p)}: ${bidWord(a.v)}`;if(/alone/.test(a.v))sit=(a.p+2)%4;
   if(a.r===2&&!ctx.down)ctx={...ctx,down:up.id};
   if(a.v!=='pass')ctx={...ctx,trump:a.r===1?up.s:a.v.replace('-alone',''),maker:a.p,alone:/alone/.test(a.v)}}
  else if(a.a==='discard'){const c=byId(a.c);hands[d].push(up);hands[d]=hands[d].filter(x=>x.id!==a.c);title=`${name(d)} ${verb(d,'pick','picks')} up the ${cs(up)} and ${verb(d,'discard','discards')}`;text=L?'':`Discarded the ${cs(c)}.`;hi=a.c}
  else{const c=byId(a.c);hands[a.p]=hands[a.p].filter(x=>x.id!==a.c);trick.push({p:a.p,c});hi=a.c;title=`Trick ${n+1}: ${name(a.p)} ${verb(a.p,'play','plays')} ${cs(c)}`}
  if(a.a==='play')facesOn=true;
  const st={ctx,faces:facesOn||a.a==='play'?facesAt(rec.acts.indexOf(a)):null,kind:a.a,p:a.p,title,hands:snap(),trick:trick.map(t=>({p:t.p,c:t.c.id})),up:a.a==='bid'&&a.r===1?up.id:null,hi,tricks:[...tr],sit,dsit,
   pub:L?L.pub:'',full:L?L.full:'',mine:M,text};
  if(a.a==='play'&&trick.length===4-(sit>=0)-(dsit>=0)){
   const led=eff(trick[0].c,trump),w=win({trick,trump,led}).p;tr[team(w)]++;n++;st.won=w;st.tricks=[...tr];
   st.text=`${name(w)} ${verb(w,'take','takes')} trick ${n}.`;trick=[]}
  steps.push(st)}
 if(r.trump){const ws=r.who===team(r.maker)?'make':'euchre';
  steps.push({ctx,faces:facesAt(rec.acts.length),kind:'result',title:'Result',text:`${name(r.maker)} called ${r.trump}${r.alone?' alone':''}${r.defAlone!=null?`, and ${name(r.defAlone)} ${verb(r.defAlone,'defend','defends')} alone`:''}. Tricks: ${pnp()?'N–S':'us'} ${r.tricks[0]}, ${pnp()?'E–W':'them'} ${r.tricks[1]}. ${ws==='make'?'Makers':'Defenders'} score ${r.pts}.`,hands:snap(),trick:[],tricks:[...tr],sit,dsit})}
 else if(r.redeal)steps.push({ctx,kind:'result',title:'Result',text:r.call?`${name(r.p)} called ${CALL_NAME[r.call]||r.call}: the same dealer deals again.`:'Nobody called trump: redeal.',hands:snap(),trick:[],tricks:[0,0],sit,dsit});
 return steps}
const isHumanAt=p=>pnp()?isHuman(p):p===0;
let RP=null;
const rpChip=id=>{const c=byId(id);return `<span class="rch${red(c.s)?' r':''}">${cs(c)}</span>`};
function rpSeat(st,p,rel){
 const cards=st.hands[p].map(id=>id===st.hi?'':rpChip(id)).join('');
 const fc=st.faces&&st.faces[p];
 return `<div class="rps rp${rel}${st.p===p&&st.kind!=='deal'&&st.kind!=='result'?' on':''}"><b>${esc(name(p))}${fc?` <span role="img" aria-label="${esc(faceText(p,fc.face,true))}${fc.bluff?', bluffing':''}">${FACES[fc.face][0]}</span>${fc.bluff?'<small> bluff</small>':''}${fc.chosen?'<small> chosen</small>':''}`:''}</b>${st.sit===p||st.dsit===p?'<small>sitting out</small>':''}<span class="rcards">${cards||'<small>no cards</small>'}</span></div>`}
function rpRender(){
 const st=RP.steps[RP.i],last=RP.steps.length-1,v=view;
 const ctr=st.trick.length?st.trick.map(t=>`<span class="rpt t${(t.p-v+4)%4}${t.c===st.hi?' hi':''}">${rpChip(t.c)}</span>`).join(''):st.up?`<span class="rpt up">${rpChip(st.up)}<small>up card</small></span>`:st.hi&&st.kind==='discard'?`<span class="rpt up">${rpChip(st.hi)}<small>discarded</small></span>`:'';
 $('rpTable').innerHTML=[1,2,3,0].map(r=>rpSeat(st,(v+r)%4,r)).join('')+`<div class="rpc">${ctr}</div>`;
 const why=st.mine?`<ul class="log">${mineItem(st.mine)}</ul>`:st.pub?`<p>${esc(st.pub)}</p><p class="ev">${esc(st.full)}</p>`:'';
 const x=st.ctx||{},ctxTxt=x.trump?`Trump ${x.trump}, called by ${x.maker===0&&!pnp()?'you':name(x.maker)}${x.alone?' alone':''}`:x.down?`${cs(byId(x.down))} turned down`:'No trump yet';
 const seatTxt=p=>`${name(p)}${st.sit===p||st.dsit===p?' (sitting out)':''}: ${st.hands[p].map(id=>cs(byId(id))).join(' ')||'no cards'}`;
 const ftxt=st.faces?[0,1,2,3].filter(p=>st.faces[p]).map(p=>`${faceText(p,st.faces[p].face,true)}${st.faces[p].bluff?' (bluffing)':''}${st.faces[p].chosen?' (chosen)':''}`).join('. '):'';
 $('rpCards').textContent=`Cards at this step. ${ftxt?`Table talk: ${ftxt}. `:''}${st.up?`Up card: ${cs(byId(st.up))}. `:''}${st.kind==='discard'&&st.hi?`${name(st.p)} discarded the ${cs(byId(st.hi))}. `:''}${[0,1,2,3].map(seatTxt).join('. ')}.${st.trick.length?` On the table: ${st.trick.map(t=>`${name(t.p)} ${cs(byId(t.c))}`).join(', ')}.`:''}`;
 $('rpStep').innerHTML=`<p class="rpn">Step ${RP.i+1} of ${last+1} · ${esc(ctxTxt)} · Tricks ${pnp()?'N–S':'us'} ${st.tricks[0]}, ${pnp()?'E–W':'them'} ${st.tricks[1]}</p><h3 class="dh3">${esc(st.title)}</h3>${st.text?`<p><b>${esc(st.text)}</b></p>`:''}`;
 $('rpWhy').innerHTML=why;
 $('rpPrev').disabled=RP.i===0;$('rpNext').disabled=RP.i===last;
 for(const b of document.querySelectorAll('#rpJump [data-j]'))b.setAttribute('aria-current',String(+b.dataset.j<=RP.i&&(+b.dataset.n>RP.i)))}
function rpGo(i){if(!RP)return;RP.i=Math.max(0,Math.min(RP.steps.length-1,i));rpRender()}
// A miss is any decision the coach would have made differently: a play 0.1 points or more worse than the best,
// or a bid the coach disagreed with that wasn't a close call. A hand with no misses earns a star.
const cardKind=m=>m.k==='play'||m.k==='discard'; // judged by points against the best card (#81: discards too)
const isMiss=m=>cardKind(m)?!m.forced&&m.gap>=TIE:m.choice!==m.coach&&!m.close;
// A star has to be earned: the hand must have held at least one card choice that mattered (some legal card
// 0.3 points or more worse than the best), so passes, forced cards and coin-flip choices alone earn nothing.
const tested=m=>cardKind(m)&&!m.forced&&m.opts&&m.opts.length>1&&Math.max(...m.opts.map(o=>o[1]))-Math.min(...m.opts.map(o=>o[1]))>=MAJOR;
const perfectPlayers=(mine=H.mine||[])=>[0,1,2,3].filter(p=>mine.some(m=>m.p===p&&tested(m))&&!mine.some(m=>m.p===p&&isMiss(m)));
function mistakesHtml(steps){
 const M=H.mine||[],X=majorMistakes(),bigAll=majorMistakes(M,true).length;
 if(!M.length)return '';
 const stars=perfectPlayers(),moreBig=bigAll-X.length,small=M.filter(isMiss).length-bigAll;
 const star=stars.length?`<p class="star"><span aria-hidden="true">★</span> ${pnp()?`Perfect hand: ${stars.map(p=>esc(name(p))).join(', ')}. Every bid, discard and play matched the coach or was within 0.1 points of it.`:'Perfect hand! Every bid, discard and play matched the coach or was within 0.1 points of it.'} <small>(Points lost counts card plays only.)</small></p>`:'';
 if(!X.length)return star&&!pnp()?star:`<h3 class="dh3">What you missed</h3>${star}${`<p class="note">No big misses: nothing cost ${MAJOR} points or more.${small>0?` ${small===1?'One smaller miss is':`${small} smaller misses are`} marked in yellow in the replay.`:''}</p>`}`;
 return `<h3 class="dh3">What you missed</h3>${star}<ul class="log" id="rpMist">${X.map(({m})=>{const i=steps.findIndex(s=>s.mine===m);return mineItem(m).replace(/<\/li>$/,`${i>=0?`<button class="tbtn rpgo" data-s="${i}">See it in the replay</button>`:''}</li>`)}).join('')}</ul>${moreBig>0?`<p class="note">${moreBig===1?'One more big miss':`${moreBig} more big misses`} and ${small} smaller ${small===1?'one':'ones'} are marked in yellow in the replay.</p>`:small>0?`<p class="note">${small===1?'One smaller miss is':`${small} smaller misses are`} marked in yellow in the replay.</p>`:''}`}
function openReplay(at=0){
 const steps=replaySteps();RP={steps,i:Math.max(0,Math.min(steps.length-1,at))};
 // jump points: bidding, each trick's first card, and the result
 const J=[['Deal',0]];steps.forEach((s,i)=>{if(s.kind==='play'&&steps[i-1]&&(steps[i-1].kind!=='play'||steps[i-1].won!=null))J.push([`Trick ${J.filter(j=>/^Trick/.test(j[0])).length+1}`,i])});
 if(steps[steps.length-1].kind==='result')J.push(['Result',steps.length-1]);
 const jumps=J.map(([l,i],k)=>`<button class="tbtn" data-j="${i}" data-n="${k+1<J.length?J[k+1][1]:steps.length}">${l}</button>`).join('');
 openSheet('Hand review',`${mistakesHtml(steps)}${mineHtml()}
  <h3 class="dh3">Replay</h3>
  <div id="rpJump" class="rpj">${jumps}</div>
  <div id="rpStep" aria-live="polite"></div>
  <div id="rpTable" class="rpt-table" aria-hidden="true"></div>
  <p id="rpCards" class="sr"></p>
  <div id="rpWhy" aria-live="polite"></div>
  <div class="rrow rpnav"><button class="btn" id="rpPrev">‹ Back</button><button class="btn pri" id="rpNext">Next ›</button></div>
  <p class="note">Every hand is shown, with each computer player's numbers. Use the arrow keys or Back and Next.</p>`);
 $('rpPrev').addEventListener('click',()=>rpGo(RP.i-1));$('rpNext').addEventListener('click',()=>rpGo(RP.i+1));
 $('rpJump').addEventListener('click',e=>{const b=e.target.closest('[data-j]');if(b)rpGo(+b.dataset.j)});
 document.getElementById('rpMist')?.addEventListener('click',e=>{const b=e.target.closest('[data-s]');if(!b)return;rpGo(+b.dataset.s);const t=$('rpStep');t.scrollIntoView?.({block:'start',behavior:window.matchMedia?.('(prefers-reduced-motion: reduce)').matches?'auto':'smooth'});t.setAttribute('tabindex','-1');t.focus({preventScroll:true})});
 rpRender()}
// Major mistakes come first in the review: plays that cost 0.3 points or more, and bids where the coach disagreed
// by 0.3 or more (not a close call), biggest first, at most 3.
const MAJOR=0.3;
// The end-of-hand line for one player: a star, the number of big misses (all of them, not just the 3 listed), or points lost.
function missLine(mine,cost){const X=majorMistakes(mine,true);return perfectPlayers(mine).includes(0)?' ★ Perfect hand!':X.length?` What you missed: ${X.length} big ${X.length===1?'miss':'misses'} in Hand review.`:cost>=TIE?` Your plays cost about ${cost.toFixed(1)} points: see Hand review.`:''}
function majorMistakes(mine=H.mine||[],all=false){
 const X=mine.map(m=>({m,size:cardKind(m)?(m.forced?0:m.gap):m.choice!==m.coach&&!m.close?m.size||0:0})).filter(x=>x.size>=MAJOR).sort((a,b)=>b.size-a.size);
 return all?X:X.slice(0,3)}
function openWhy(focus){
 if(H.phase==='done'&&H.record&&H.record.result){openReplay(0);return}
 const done=H.phase==='done',L=H.log.map((e,i)=>({...e,i})).reverse();
 if(focus!=null)L.sort((a,b)=>(b.i===focus)-(a.i===focus));
 const items=L.map(e=>`<li class="${e.i===focus?'f':''}"><div class="a">${name(e.p)}: ${esc(e.a)}</div><div>${esc(e.pub)}</div>${done?`<div class="ev">${esc(e.full)}</div>`:''}</li>`).join('');
 openSheet(done?'Hand review':'Why?',(done?mineHtml()+'<p class="note">Each computer player\'s cards and the numbers behind every decision this hand.</p>':'<p class="note">Reasons shown here use only what you could see at the table. The full reasoning, with each player\'s cards and numbers, opens when the hand ends.</p>')+(items?`<ul class="log">${items}</ul>`:'<p>No computer decisions yet this hand.</p>'))}

// A card face (#52): the traditional deck in cards.js where it is loaded (the page), else the plain rank and suit (the
// tests in Node, or if cards.js is missing). Either way the same element, classes, id, label and click target.
const ART=typeof CARD_ART==='object'&&CARD_ART?CARD_ART:null,artSrc={};
const artOf=id=>ART&&ART[id]?artSrc[id]||(artSrc[id]='data:image/svg+xml,'+encodeURIComponent(ART[id])):null;
const face=(c,tag='div',cls='',dis='')=>{const a=artOf(c.id);return `<${tag} class="card ${red(c.s)?'red':''} ${a?'art':''} ${cls}" data-id="${c.id}" ${dis} aria-label="${cardName(c)}">${a?`<img src="${a}" alt="" draggable="false">`:`<span class="tl">${c.r}<br>${c.s}</span><span class="pip">${c.s}</span>`}</${tag}>`};
function badges(V,p){
 const b=[];
 if(V.dealer===p)b.push('<span class="bd">Dealer</span>');
 if(V.maker===p)b.push(`<span class="bd mk">Called ${V.trump}${V.alone?' alone':''}</span>`);
 if(V.dsit>=0&&(V.dsit+2)%4===p)b.push('<span class="bd mk">Defending alone</span>'); // the lone defender stays marked all hand (PR #94 review)
 if(V.sit===p||V.dsit===p)b.push('<span class="bd">Sitting out</span>');
 if(V.say[p])b.push(`<span class="bd say">${V.say[p]}</span>`);
 if(V.faces&&V.faces[p])b.push(`<span class="bd face" role="img" aria-label="${esc(faceTextV(V,p,V.faces[p].face))}">${FACES[V.faces[p].face][0]}</span>`);
 return b.join('')}
function sorted(h,t){
 const order=t?[t,...SUITS.filter(s=>s!==t)]:SUITS;
 return [...h].sort((a,b)=>{const ea=eff(a,t),eb=eff(b,t);return ea!==eb?order.indexOf(ea)-order.indexOf(eb):val(b,t)-val(a,t)})}
// Keyboard users keep their place: redrawing replaces buttons, so note which one had focus and focus its replacement.
const focusKey=()=>{const e=document.activeElement;if(!e||!e.closest)return null;for(const [sel,attr] of [['#tools [data-t]','t'],['#acts [data-v]','v'],['#hand [data-id]','id'],['#ctr [data-li]','li'],['#facepick [data-face]','face']]){const m=e.closest(sel);if(m)return `${sel.split(' ')[0]} [data-${attr}="${m.dataset[attr]}"]`}return null};
function render(){const fk=focusKey();renderNow();if(fk&&!document.activeElement?.closest?.(fk.split(' ')[0])){const e=document.querySelector(fk);if(e&&!e.disabled)e.focus()}}
function renderNow(){
 if(!H){pipStage=false;drawHeader(tableInfo(),S.score,devicePrefs());return}
 drawTable(seatView(view),deviceUI())}
// The score header, from the table's public facts and the score alone. Shown only when the target isn't the usual 10.
function drawHeader(T,score,prefs){
 $('us').textContent=score[0];$('them').textContent=score[1];pipTarget=T.target;pipPrefs=prefs;headPips.sync(score.slice());
 {const g=$('tgt');if(g){g.hidden=T.target===10;g.textContent=`to ${T.target}`}}
 {const n=$('targetNote');if(n)n.textContent=T.nextTarget!=null&&T.nextTarget!==T.target?`This game is still to ${T.target}. The next one will be to ${T.nextTarget}.`:T.graduation?'Graduation games are always to 10.':''}
 $('usL').textContent=T.pnp?'N–S':'Us';$('themL').textContent=T.pnp?'E–W':'Them'}
// This device's own state for drawing: the prompt and its buttons, the cards it may pick, covered cards during a
// handoff, Hint's suggestion, and whether a finished hand is kept for a report. None of it is game state.
// This device's looks and sound, a copy (SETTING_OWNERS.device).
const devicePrefs=()=>({cardPair:S.cardPair,cardColors:S.cardColors,revealSound:S.revealSound,speed:S.speed,claimShow:S.claimShow==='all'?'all':'out',coaching:S.coaching});
const deviceUI=()=>({prefs:devicePrefs(),msg:H.msg,guide:H.guide||'',cover:covered(),act,pick,rec:coachingOf(S)==='off'?null:H.rec,recBid:coachingOf(S)==='off'?null:H.recBid,recAlone:coachingOf(S)==='off'?null:H.recAlone??null,forced:H.forced,hasLast:!!lastRecord});
// Draw the table for seat V.seat from its view (seatView) and this device's state (deviceUI) alone: no game state.
// Online, a phone has exactly these two. web/tests/tableview.js checks it, with the game state made to throw.
function drawTable(V,U){
 const me=V.seat,T=V.table,pnpV=T.pnp;
 pipStage=V.phase==='done';drawHeader(T,V.score,U.prefs);
 // Trump (#78): the suit's symbol, large, and its name, so it never rests on colour alone; who called it, and a badge when
// they went alone. Read aloud as "East called Diamonds as trump, alone" (David's wording, Dec 28). During bidding there is no trump yet.
 $('trumpv').innerHTML=V.trump?`<span class="tchip"><span class="tsu${red(V.trump)?' r':''}" aria-hidden="true">${V.trump}</span><span class="ttx"><span class="tby">${nameV(V,V.maker)} called </span><b>${SN[V.trump]}</b> as trump</span>${V.alone?'<span class="tal"><span class="sr">, </span>alone</span>':''}</span>`:'<span class="tnone">Trump: —</span>';
 $('tk').textContent=V.trump?(pnpV?`Tricks: N–S ${V.tricks[0]} · E–W ${V.tricks[1]}`:`Tricks: us ${V.tricks[0]} · them ${V.tricks[1]}`):'';
 drawDealBtn(V.fairCode,V.fairCheck); // always drawn, so a missing code can never leave the last state showing
 for(const r of [1,2,3]){const p=(me+r)%4,e=$('seat'+r);e.className=e.className.replace(/ turn/g,'')+(V.turn===p?' turn':''); // seat elements are positions; the table turns to face the seat
  e.innerHTML=`<div class="nm">${nameV(V,p)}</div><div class="badges">${badges(V,p)}</div><div class="backs" role="img" aria-label="${V.counts[p]} cards">${'<i></i>'.repeat(V.counts[p])}</div>`}
 $('ctr').innerHTML=V.up?`<div class="upw">${face(byId(V.up),'div',V.down?'down':'')}<small>${V.down?'Turned down':'Up card'}</small></div>`:
  V.trick.map(({p,c,li})=>(c=byId(c),li>=0?`<button class="spot p${(p-me+4)%4} ${V.win===p?'win':''}" data-li="${li}" aria-label="${nameV(V,p)} played ${cardName(c)}. Why?">${face(c)}</button>`:`<div class="spot p${(p-me+4)%4} ${V.win===p?'win':''}">${face(c)}</div>`)).join('');
 $('me').className='me'+(V.turn===me?' turn':'');
 $('mename').textContent=!pnpV?'You':U.cover?'':nameV(V,me);
 $('mebadges').innerHTML=badges(V,me);
 {const fp=$('facepick');if(fp){const show=canPickFaceV(V,U);fp.hidden=!show;fp.innerHTML=show?`<span class="fpl">Your face:</span>${Object.entries(FACES).map(([k,[e,l]])=>{const on=!!(V.faces[me]&&V.faces[me].face===k);return `<button class="fpb${on?' on':''}" data-face="${k}" aria-pressed="${on}" aria-label="${esc(l.replace('looks','Look').replace('has','Keep'))}">${e}</button>`}).join('')}`:''}}
 $('msg').textContent=(T.daily?'Daily deal · ':'')+(T.graduation?'Graduation · Easy opponents · '+(T.graduation.hands<=2?'Hints on':T.graduation.hands<=4?'Bidding hints only':'Play on your own')+'. ':'')+U.msg;
 const mine=V.turn===me&&T.seats[me].human&&!U.cover&&(U.act||U.pick)&&V.phase!=='done'&&!(U.act&&U.act.noHint);
 {const gd=$('guide');if(gd){const on=!!(mine&&V.policy.hint&&coachingOf(U.prefs)==='auto'&&U.guide);gd.hidden=!on;gd.textContent=on?U.guide:''}} // automatic coaching (#83): only for the person deciding now, only where the table offers guidance
 $('tools').innerHTML=(V.log.length||V.phase==='done'&&V.result&&(V.result.trump||V.result.call)?`<button class="tbtn" data-t="why">${V.phase==='done'?'Hand review':'Why?'}</button>`:'')+(mine&&V.policy.hint&&coachingOf(U.prefs)!=='off'?'<button class="tbtn" data-t="hint">Hint</button>':'')+((V.acts.length&&(!pnpV||V.phase==='done'))||U.hasLast?'<button class="tbtn" data-t="report">Report</button>':'');
 $('acts').innerHTML=U.act?(U.act.aloneOpt?`<label class="alone${U.recAlone?' rec':''}"><input type="checkbox" id="al"${U.act.al?' checked':''}> Go alone</label>`:'')+U.act.btns.map(([v,l,c])=>`<button class="btn ${c||''} ${U.recBid===v?'rec':''}" data-v="${v}">${l}</button>`).join(''):'';
 $('hand').innerHTML=U.cover?'<p class="cover">Cards hidden until the next player takes the phone.</p>':sorted(V.hand.map(byId),V.trump).map(c=>{const ok=U.pick&&U.pick.ids.has(c.id);return face(c,'button',U.pick?(ok?'ok':'dim')+(ok&&U.forced===c.id?' forced':ok&&U.rec===c.id?' rec':''):'',ok?'':'disabled')}).join('');
}

$('acts').addEventListener('change',e=>{if(e.target&&e.target.id==='al'&&act)act.al=e.target.checked}); // a redraw (a face pick) keeps it
$('acts').addEventListener('click',e=>{const b=e.target.closest('[data-v]');if(!b||!act||gateShut())return;const r=act.res,al=$('al')?.checked;act=null;pend=null;H.recBid=H.rec=H.recAlone=null;H.guide='';r({v:b.dataset.v,al})});
$('hand').addEventListener('click',e=>{const b=e.target.closest('[data-id]');if(!b||!pick||!pick.ids.has(b.dataset.id)||gateShut())return;closeSheet();const r=pick.res;pick=null;pend=null;H.rec=H.recBid=H.forced=H.recAlone=null;H.guide='';r(b.dataset.id)});
$('sheet').addEventListener('keydown',e=>{if(!RP||!$('rpStep')||e.target.closest('textarea,input,select'))return;if(e.key==='ArrowRight'){rpGo(RP.i+1);e.preventDefault()}else if(e.key==='ArrowLeft'){rpGo(RP.i-1);e.preventDefault()}});
$('tools').addEventListener('click',e=>{const b=e.target.closest('[data-t]');if(!b)return;b.dataset.t==='why'?openWhy():b.dataset.t==='report'?openReport():coach()});
$('ctr').addEventListener('click',e=>{const s=e.target.closest('.spot');if(!s)return;const li=+s.dataset.li;if(li>=0)openWhy(li)});
$('shX').addEventListener('click',closeSheet);
$('dealc').addEventListener('click',()=>{if(H&&H.record)openDeal()});
$('sheet').addEventListener('click',e=>{if(e.target.id==='sheet')closeSheet()});
addEventListener('keydown',e=>{if(e.key==='Escape')closeSheet()});
$('gear').addEventListener('click',()=>showSettings($('settings').hidden));
// Rule changes are held until the next hand starts, as the Settings panel says, so a hand never changes rules midway.
const setRule=(k,v)=>{S.pending={...(S.pending||{}),[k]:v};save()};
$('optStick').addEventListener('change',e=>setRule('stick',e.target.checked));
$('optAlone').addEventListener('change',e=>setRule('alone',e.target.checked));
$('optCanadian').addEventListener('change',e=>setRule('canadian',e.target.checked));
$('optTableTalk').addEventListener('change',e=>setRule('tableTalk',e.target.checked));
$('optAceNoFace').addEventListener('change',e=>setRule('aceNoFace',e.target.checked));
$('optNoTrump').addEventListener('change',e=>setRule('noTrump',e.target.checked));
$('optDefendAlone').addEventListener('change',e=>setRule('defendAlone',e.target.checked));
$('optClaim').addEventListener('change',e=>setRule('claim',e.target.checked));
$('optClaimShow').addEventListener('change',e=>{S.claimShow=e.target.value==='all'?'all':'out';save()}); // a device setting: how this phone shows a claim
$('optFarmer').addEventListener('change',e=>setRule('farmer',farmerForm({farmer:e.target.value})));
$('optCards').addEventListener('change',e=>{const v=e.target.value;S.cardPair=v==='none'||/^\d+-\d+$/.test(v)?v:S.cardPair;save();pipPrefs=devicePrefs();headPips.sync(S.score.slice());keepPips.sync(kScore().sc);render();if(mode==='keeper')renderKeeper();cardPreview(settingsTarget())}); // both places at once, even the hidden Score tab, so no cancelled reveal keeps ticking
$('optCardColors').addEventListener('change',e=>{S.cardColors=e.target.value==='br'?'br':'rb';save();pipPrefs=devicePrefs();headPips.redraw();keepPips.redraw();if(mode==='keeper')renderKeeper();cardPreview(settingsTarget())});
$('optSound').addEventListener('change',e=>{S.revealSound=e.target.checked;save();pipPrefs=devicePrefs()}); // a device setting changes the header animator's own copy at once, even mid-reveal or behind another tab
$('optSpeed').addEventListener('change',e=>{const v=e.target.value;S.speed=isSpeed(v)?v:'normal';save();pipPrefs=devicePrefs()}); // this device's pace, from the next beat
$('optCoaching').addEventListener('change',e=>{const v=e.target.value;S.coaching=COACHING.includes(v)?v:'request';save();if(H&&(S.coaching==='off'||H.guide)){H.guide='';H.rec=H.recBid=H.recAlone=null;if(S.coaching==='off')closeSheet()}render()}); // this device's coaching (#83): from the next decision; leaving automatic takes its suggestion down, and Off takes down every suggestion, asked for or not at once
$('facepick').addEventListener('click',e=>{const b=e.target.closest('[data-face]');if(b)pickMyFace(b.dataset.face)});
$('optDiff').addEventListener('change',e=>setRule('diff',e.target.value));
$('optTarget').addEventListener('change',e=>{const v=+e.target.value;if(!TARGETS.includes(v))return;suggestPair(v);cardOptions(v);
 if(!S.score[0]&&!S.score[1]&&!S.graduation&&!S.dailyOn){S.target=v;delete S.nextTarget;S.gameTo=v;if(H&&H.record&&H.record.settings&&!H.record.result)H.record.settings.target=v} // at 0–0: this game, and the hand being played
 else S.nextTarget=v; // mid-game (or a graduation game, always to 10): from the next game
 save();targetNote();render()});
// The scoring-card choices for the points to win shown in Settings (the next game's, if one is queued).
const settingsTarget=()=>S.nextTarget??(TARGETS.includes(S.target)?S.target:10);
function cardOptions(T=settingsTarget()){const sel=$('optCards');if(!sel)return;const cur=pairFor(T);
 const label=p=>{const sc=schemeOf(T,p.join('-'));return sc.cycles===2?`${p.join(' and ')} (a sideways card marks five)`:`${p.join(' and ')}`};
 sel.innerHTML=(CARD_PAIRS[T]||[]).map(p=>`<option value="${p.join('-')}"${cur&&cur.join('-')===p.join('-')?' selected':''}>${label(p)}</option>`).join('')+`<option value="none"${cur?'':' selected'}>Numbers only</option>`;sel.value=cur?cur.join('-'):'none';
 cardPreview(T)}
// Settings shows the chosen cards at two scores (5 and 9 in a game to 10), and says how to read them.
function cardPreview(T){const e=$('cardPrev'),note=$('cardNote');const sc=schemeOf(T,S.cardPair),red=teamRed(0);
 if(note)note.textContent=!(CARD_PAIRS[T]||[]).length?`No pair of cards can show every score to ${T} by covering pips, so this game keeps score in numbers.`:
  sc&&sc.cycles===2?'Two small cards beside each score, as players keep score at a real table: the pips you can see are the score, and a sideways card counts five more.':
  'Two small cards beside each score, as players keep score at a real table: the pips you can see are the score.';
 if(!e)return;if(!sc){e.innerHTML='';return}
 const at=T===10?[5,9]:[Math.floor(sc.cap/2),sc.cap-1];
 e.innerHTML=at.map(n=>`<figure><span class="pv" id="pv${n}"></span><figcaption>${n}</figcaption></figure>`).join('');
 for(const n of at){const p=$('pv'+n);if(p&&p.innerHTML!==undefined){if(p.dataset)p.dataset.sk='';paintCards(p,scoreCards(sc,scorePose(sc,n),red,70))}}}
function targetNote(){const n=$('targetNote');if(!n)return;const T=tableInfo();n.textContent=T.nextTarget!=null&&T.nextTarget!==T.target?`This game is still to ${T.target}. The next one will be to ${T.nextTarget}.`:T.graduation?'Graduation games are always to 10.':''}
$('statsb').addEventListener('click',()=>{showSettings(false);$('gear').focus();openStats()});$('datab').addEventListener('click',()=>{showSettings(false);$('gear').focus();openData()}); // Settings closes, so Close returns focus to the Settings (gear) button
/* ---------- Players: pass-and-play setup ---------- */
function openPlayers(){hold('modal',true);
 const T=S.table||{humans:[true,false,false,false],names:['','','','']},dir=['','on your left','across from you','on your right'];
 const row=p=>`<div class="prow"><div class="pseat"><b>${COMPASS[p]}</b><small>${p?dir[p]:'you, holding the phone'}</small></div>
  ${p?`<select id="pk${p}" aria-label="${COMPASS[p]}: person or computer"><option value="c">Computer</option><option value="h" ${T.humans[p]?'selected':''}>Person</option></select>`:'<span class="pfix">Person</span>'}
  <input id="pn${p}" maxlength="12" autocomplete="off" placeholder="${COMPASS[p]}" aria-label="${COMPASS[p]}: name (optional)" value="${esc(cleanName(T.names&&T.names[p]))}"></div>`;
 openSheet('Players',`<p class="note">Play with friends on this phone. Seats go around the table to the left: South, West, North, East. Partners sit across: North and South against East and West. When it's someone's turn, the cards are covered and the screen says who to pass to.</p>
  ${[0,1,2,3].map(row).join('')}
  <p class="note">Computer players fill the empty seats. On West and East they play at the Opponents level; on North they play their best. With nobody but you, it's the usual game against the computer.</p>
  <div class="rrow"><button class="btn pri" id="pGo">Start new game</button></div>
  <p class="note">Starting clears the current score.</p>`);
 const sync=()=>{for(const p of [1,2,3])$('pn'+p).disabled=$('pk'+p).value!=='h'};sync();
 for(const p of [1,2,3])$('pk'+p).addEventListener('change',sync);
 $('pGo').addEventListener('click',()=>{const humans=[true,...[1,2,3].map(p=>$('pk'+p).value==='h')];
  const names=[0,1,2,3].map(p=>humans[p]?cleanName($('pn'+p).value):'');closeSheet();newGame(false,humans.some((h,p)=>p&&h)?{humans,names}:null)})}
$('playersb').addEventListener('click',()=>{showSettings(false);$('gear').focus();openPlayers()});
$('newg').addEventListener('click',()=>{showSettings(false);newGame()});


/* ---------- Learn mode ---------- */
const LV=[
 {t:'Card ranking and bowers',d:'Which card wins a trick, and how the two jacks become the top trump.',n:10,pass:8},
 {t:'Following suit',d:'Which cards you are allowed to play, including the left bower trap.',n:8,pass:6},
 {t:'Calling trump',d:'Order it up or pass? Each answer is checked against 300 simulated deals.',n:8,pass:6},
 {t:'Partner play',d:'Choose a lead or help your partner finish a trick.',n:8,pass:6},
 {t:'Going alone and stuck',d:'Choose whether to take your partner along and what to call when you cannot pass.',n:8,pass:6}];
let LS=null;
const pickSuit=()=>SUITS[Math.random()*4|0];
const rnd=a=>a[Math.random()*a.length|0];
const chip=(l,s)=>`<span class="chip">${l} <b class="${red(s)?'r':''}">${s}</b></span>`;
function qWin(){
 const t=pickSuit(),cards=shuffle([...ALL]).slice(0,4);
 if(Math.random()<.6){const j=rnd(ALL.filter(c=>c.r==='J'&&(c.s===t||c.s===mate(t))));if(!cards.includes(j))cards[1+(Math.random()*3|0)]=j}
 const led=eff(cards[0],t),w=cards.reduce((a,b)=>pow(b,t,led)>pow(a,t,led)?b:a);
 return {type:'win',t,cards,led,ans:w.id}}
function whyWin(w,t,led){
 if(w.r==='J'&&w.s===t)return `${cs(w)} is the right bower: the jack of trump, the highest card in the game.`;
 if(w.r==='J'&&w.s===mate(t))return `${cs(w)} is the left bower. With ${t} as trump, the jack of the other ${red(t)?'red':'black'} suit becomes a trump, second only to the right bower.`;
 if(eff(w,t)===t)return led===t?`Trump was led, and ${cs(w)} was the highest trump played. Trump ranks: right bower, left bower, A, K, Q, 10, 9.`:`${cs(w)} is a trump, and any trump beats every card of the suit that was led.`;
 return `Nobody played trump, so the highest ${led} wins. Cards of other suits can't win the trick.`}
function qSuit(){
 const t=pickSuit(),x=Math.random(),js=x<.45?mate(t):x<.7?t:rnd(SUITS.filter(s=>s!==t&&s!==mate(t))),j=ALL.find(c=>c.r==='J'&&c.s===js);
 return {type:'suit',t,card:j,ans:eff(j,t)}}
function whySuit(j,t){
 if(j.s===mate(t))return `With ${t} as trump, ${cs(j)} is the left bower, so it counts as ${t}, not ${j.s}. It follows ${t} leads and never follows ${j.s}.`;
 if(j.s===t)return `${cs(j)} is the right bower, the top trump. It stays ${t}.`;
 return `Only the two jacks of the trump color change suit. ${cs(j)} is a different color from ${t}, so it stays ${j.s}.`}
function qLegal(){
 const t=pickSuit(),deck=shuffle([...ALL]),hand=deck.slice(0,5);let lead=deck[5];
 if(Math.random()<.5){const lb=ALL.find(c=>c.r==='J'&&c.s===mate(t));if(lb!==lead){if(!hand.includes(lb))hand[0]=lb;lead=rnd(ALL.filter(c=>c.s===mate(t)&&c.r!=='J'&&!hand.includes(c)))}}
 const led=eff(lead,t);return {type:'legal',t,hand,lead,led,ans:new Set(legal(hand,led,t).map(c=>c.id))}}
function whyLegal(q){
 const {hand,t,led}=q,f=hand.filter(c=>eff(c,t)===led),lb=hand.find(c=>c.r==='J'&&c.s===mate(t));
 let m=f.length?`${led} was led, and you have ${f.length===1?'one':f.length} card${f.length>1?'s':''} that ${f.length>1?'follow':'follows'} it (${f.map(cs).join(', ')}), so you must play one of ${f.length>1?'those':'that'}.`:`You have no ${led}, so you can play any card, trump or not.`;
 if(lb&&led===mate(t))m+=` The ${cs(lb)} looks like a ${led}, but it's the left bower, a ${t}, so it doesn't follow ${led}.`;
 if(lb&&led===t)m+=` The ${cs(lb)} is the left bower, so it counts as trump and does follow a ${t} lead.`;
 return m}
function qCall(){
 const deck=shuffle([...ALL]),up=deck[0],t=up.s;let hand;
 if(Math.random()<.6){const tr=shuffle(deck.slice(1).filter(c=>eff(c,t)===t)).slice(0,2+(Math.random()*2|0));hand=[...tr,...deck.slice(1).filter(c=>!tr.includes(c)).slice(0,5-tr.length)]}
 else hand=deck.slice(1,6);
 const d=Math.random()*4|0,ev=simBidX(hand,0,d,up,t,false,1,NBID);
 return {type:'call',t,up,hand,d,ev}}
function whyCall(q){
 const {hand,t,up,d,ev}=q,h=d===0?(()=>{const h6=[...hand,up],x=discardChoice(h6,t);return h6.filter(c=>c!==x)})():hand;
 const tr=h.filter(c=>eff(c,t)===t),rb=tr.some(c=>c.r==='J'&&c.s===t),lb=tr.some(c=>c.r==='J'&&c.s===mate(t)),aces=h.filter(c=>c.r==='A'&&eff(c,t)!==t).length;
 let m=`Ordering ${t} up averaged ${fmt(ev)} points for your team over ${NBID} simulated deals. A good rule is to call at about ${fmt(TH)} or better. `;
 m+=`${d===0?'After picking up and discarding, you':'You'} hold ${tr.length} trump${rb&&lb?' including both bowers':rb?' including the right bower':lb?' including the left bower':''}${aces?` and ${aces} off-suit ace${aces>1?'s':''}`:''}. `;
 m+=d===0?`As dealer you get the ${cs(up)}.`:team(d)===0?`Your partner is dealing, so your team gets the ${cs(up)}.`:`An opponent is dealing, so ordering up hands them the ${cs(up)}.`;
 return m}
// These opening-trick positions expose only public plays, hand sizes and your own cards.
function qPartner(kind) {
 const t=pickSuit(), side=rnd(SUITS.filter(s=>s!==t)), pool=shuffle([...ALL]);
 const draw=predicate=>pool.splice(pool.findIndex(predicate),1)[0];
 const lead=kind==='lead', dealer=lead?3:1, maker=2;
 const trick=lead?[]:[
  {p:2,c:kind==='follow'?draw(c=>c.s===side&&eff(c,t)===side):draw(c=>c.s===side&&c.r==='A')},
  {p:3,c:draw(c=>eff(c,t)===side&&c.r!=='A')}
 ];
 const hand=[];
 if(kind==='follow') {
  hand.push(draw(c=>eff(c,t)===side),draw(c=>eff(c,t)===side));
 } else {
  hand.push(draw(c=>eff(c,t)===t),draw(c=>eff(c,t)!==t&&eff(c,t)!==side));
 }
 while(hand.length<5)hand.push(draw(c=>kind!=='void'||eff(c,t)!==side));
 const down=draw(c=>c.s!==t);
 const state={hands:[hand,Array(5),Array(lead?5:4),Array(lead?5:4)],trump:t,maker,
  sit:-1,alone:false,tricks:[0,0],trick,led:lead?null:side,downCard:down,
  played:new Set(trick.map(x=>x.c.id)),void:[0,1,2,3].map(()=>new Set())};
 const decision=decidePlay(0,NPLAY,state,dealer);
 return {type:'partner',kind,t,hand,trick,down,choices:decision.opts.map(o=>({id:o.c.id,label:cs(o.c),ev:o.ev}))};
}
function qAdvancedBid(kind,atNine=false) {
 const deck=shuffle([...ALL]), stuck=kind==='stuck';
 const up=deck.splice(stuck?0:deck.findIndex(c=>c.r!=='J'),1)[0], t=up.s;
 let hand=deck.slice(0,5);
 if(!stuck){
  // Give the learner a real choice: the bidding engine evaluates a solo try here.
  const right=ALL.find(c=>c.r==='J'&&c.s===t);
  const tr=deck.filter(c=>c!==right&&eff(c,t)===t).slice(0,2);
  const core=[right,...tr];
  hand=core.concat(deck.filter(c=>!core.includes(c)).slice(0,2));
 }
 const dealer=stuck?0:3, state={up,hands:[hand]}, settings={dealer,alone:true,pointsNeeded:atNine?1:Infinity};
 const choices=[];
 if(stuck){
  for(const o of bid2(0,true,state,settings).r)choices.push({id:o.s,label:SN[o.s],ev:o.ev});
 }else{
  const b=bid1(0,state,settings);
  choices.push({id:'team',label:'Order up with partner',ev:b.ev},{id:'solo',label:'Order up alone',ev:b.ea});
 }
 return {type:'advancedBid',kind,t,up,hand,choices,atNine};
}
function gradeChoice(q,id){
 const chosen=q.choices.find(o=>o.id===id);
 const best=q.choices.reduce((a,b)=>a.ev>=b.ev?a:b);
 return {chosen,best,ok:!!chosen&&best.ev-chosen.ev<=TIE+1e-9};
}
function explainChoice(q,result){
 const {chosen,best}=result;
 let why;
 if(q.type==='partner'){
  if(q.kind==='lead')why='Your partner called trump. Leading trump can draw it out of the opponents’ hands; an outside winner may also help.';
  else{const w=win({trick:q.trick,trump:q.t,led:eff(q.trick[0].c,q.t)}),who=w.p===2?`Your partner’s ${cs(w.c)}`:`East’s ${cs(w.c)}`;
   why=q.kind==='void'?`${who} is winning so far and you can’t follow suit: trump in, or throw off and keep your trump for later. West still plays after you.`:`${who} is winning so far, and West still plays after you. You must follow suit: play high enough to win the trick, or play low and save your high card.`}
 }else if(q.kind==='stuck')why='Everyone passed. As dealer you must name one of the three remaining suits. Compare your trump and your outside winners.';
 else why=q.atNine?'You already have nine points. Any successful call wins the game, so the extra points for a lone sweep cannot help. The coach counts a winning call as one point here.':'Alone, your partner sits out. Taking all five earns four points. Three or four tricks still earn one.';
 const numbers=chosen.id===best.id?'':(' Your choice averaged '+fmt(chosen.ev)+'.');
 return why+' Over 300 simulated deals, '+best.label+' averaged '+fmt(best.ev)+' points for your team.'+numbers+
  (chosen.id!==best.id&&result.ok?' The choices are close enough to earn credit.':'');
}
const realChoice=q=>{const e=q.choices.map(c=>c.ev);return Math.max(...e)-Math.min(...e)>=0.2};
const withRealChoice=make=>{let q;for(let k=0;k<20;k++){q=make();if(realChoice(q))return q}return q};
const genQ=(l,i=0)=>l===0?(Math.random()<.3?qSuit():qWin()):l===1?(Math.random()<.25?qWin():qLegal()):l===2?qCall():l===3?withRealChoice(()=>qPartner(['follow','void','lead'][i%3])):withRealChoice(()=>qAdvancedBid(i%2?'stuck':'alone',i%4===2));
function startLevel(l){LS={l,i:0,right:0,q:genQ(l),sel:new Set(),done:false,ok:false,why:''};renderLearn()}
function answer(ok,why){LS.done=true;LS.ok=ok;LS.why=why;if(ok)LS.right++;renderLearn()}
function nextQ(){const L=LV[LS.l];LS.i++;if(LS.i>=L.n){const b=S.learn[LS.l];if(b==null||LS.right>b)S.learn[LS.l]=LS.right;save()}else{LS.q=genQ(LS.l,LS.i);LS.sel=new Set();LS.done=false}renderLearn()}
/* ---------- How to play (#44): exactly the rules this game uses, with the house rules as currently set ---------- */
const RULES_LINK='https://bicyclecards.com/rules/euchre';
const sc=s=>`<span class="hs${red(s)?' r':''}">${s}</span>`;
// Shows the rules as Settings shows them: a change waiting for the next hand counts as set.
function howHtml(){
 const T=gameTarget(),R={...S,...(S.pending||{})},on=v=>v?'<b class="on">On</b>':'<b class="off">Off</b>';
 // Points to win: the game in progress keeps its target; a change shows as the next game's (PR #46 review).
 const sel=S.nextTarget??(TARGETS.includes(S.target)?S.target:10),tNote=S.graduation?` <small>graduation game${sel!==10?`; ${sel} after`:''}</small>`:sel!==T?` <small>this game; ${sel} next</small>`:'';
 const house=[['Points to win',`<b class="on">${T}</b>${tNote}`,'optTarget'],['Stick the dealer',on(R.stick),'optStick'],['Going alone',on(R.alone),'optAlone'],['Canadian loner',on(R.canadian),'optCanadian'],['Ace, no face',on(R.aceNoFace),'optAceNoFace'],["Farmer's hand",farmerForm(R)==='off'?on(false):`<b class="on">${farmerForm(R)==='swap'?'Swap three':'Redeal'}</b>`,'optFarmer'],['No ace, no face, no trump',on(R.noTrump),'optNoTrump'],['Defend alone',on(R.defendAlone),'optDefendAlone'],['Claim the rest',on(R.claim),'optClaim'],['Table talk',on(R.tableTalk),'optTableTalk']];
 return `<div class="how">
 <h3>The deal</h3><p>Four players, two teams: you and your partner sit across from each other. The deck has 24 cards: 9, 10, J, Q, K and A of each suit. Each player gets 5 cards, and one more is turned up on the leftover pile.</p>${R.aceNoFace?'<p><b>Ace, no face:</b> before bidding, a player dealt exactly one ace and four 9s or 10s (no jacks, queens or kings) may show it and call for a redeal. The same dealer deals again, and the hand doesn\'t count. This works with stick the dealer on or off.</p>':''}${farmerForm(R)==='redeal'?'<p><b>Farmer\'s hand:</b> before bidding, a player dealt only 9s and 10s may show it and call for a redeal. The same dealer deals again, and the hand doesn\'t count. This works with stick the dealer on or off.</p>':farmerForm(R)==='swap'?'<p><b>Farmer\'s hand:</b> before bidding, a player dealt only 9s and 10s may put three of them face down and take the three cards left after the deal, unseen. Only one player a hand may swap, and nobody else sees either set. This works with stick the dealer on or off.</p>':''}
 <h3>Picking trump</h3><p><b>Round one:</b> starting left of the dealer, each player can tell the dealer to pick up the turned-up card, which makes its suit trump, or pass. If someone orders it up, the dealer takes that card and discards one, unless the dealer's partner went alone: then the dealer sits out and the card stays where it is.${R.canadian?(R.alone?' With Canadian loner on, the dealer\'s partner can order it up only by going alone.':' With Canadian loner on and going alone off, the dealer\'s partner can\'t order it up at all: they can only pass in this round.'):''}</p>
 <p><b>Round two:</b> if everyone passes, the card is turned down, and each player in turn can name any other suit as trump, or pass.${R.stick?' With stick the dealer on, the dealer must name a suit if everyone else passes.':' If everyone passes again, the cards are dealt again.'}</p>
 <p>The team that picks trump is the <b>makers</b>; the other team is the <b>defenders</b>.</p>${R.noTrump?'<p><b>No ace, no face, no trump:</b> after trump is named and before the first lead, a player holding only 9s and 10s with none of the trump suit may call a misdeal. The same dealer deals again, and the hand doesn\'t count. Computer players call it only when defending.</p>':''}
 <h3>Card order</h3><p>The jack of trump (the <b>right bower</b>) is the highest card. The other jack of the same colour (the <b>left bower</b>) is next, and counts as a trump, not its printed suit. Then A, K, Q, 10, 9 of trump. In the other suits: A, K, Q, J, 10, 9.</p>
 <p class="hex">Example: with ${sc('♥')} trump, the order is J${sc('♥')}, J${sc('♦')}, A${sc('♥')}, K${sc('♥')}, Q${sc('♥')}, 10${sc('♥')}, 9${sc('♥')}. The J${sc('♦')} plays as a ${sc('♥')}.</p>
 <h3>Playing a hand</h3><p>The player left of the dealer leads any card (if that player is sitting out for a loner, the next player leads). Everyone must follow the suit that was led if they can; if they can't, they may play anything, including trump. The highest trump wins the trick; if no trump was played, the highest card of the suit led wins. The winner leads next. A hand is 5 tricks.</p>
 <h3>Going alone</h3><p>${R.alone?`When a player picks trump, they can go alone: their partner sits out the hand. Taking all 5 tricks alone scores 4.${R.canadian?' With Canadian loner on, the dealer\'s partner can order up in round one only by going alone.':''}`:`Going alone is off: every hand is played with partners.${R.canadian?' (Canadian loner is on, so the dealer\'s partner can only pass in round one.)':''}`}</p>
 <h3>Scoring</h3><ul><li>Makers take 3 or 4 tricks: 1 point.</li><li>Makers take all 5: 2 points (4 if alone).</li><li>Makers take fewer than 3 (they're <b>euchred</b>): the defenders score 2${R.defendAlone?', or 4 if one defended alone':''}.</li></ul>${R.defendAlone?'<p><b>Defend alone:</b> when a maker goes alone, each defender in turn from the dealer\'s left may defend alone before the first lead. Their partner sits out too, the lone defender leads, and a euchre scores 4.</p>':''}${R.claim?'<p><b>Claim the rest:</b> on your lead, if your cards are sure to win every trick left, whatever the cards you can\'t see, you may lay them down. The game checks it first. The tricks count the same; Settings says whether this phone shows a claim all at once or plays it out.</p>':''}<p>The first team to reach <b>${T}</b> points or more wins the game.</p>
 <h3>Table talk</h3><p>${R.tableTalk?'Table talk is on.':'Table talk is an optional house rule, off now.'} When it's on, each computer player shows a face based only on its own cards: 😏 confident, 😬 worried, or 😐 a poker face. During bidding the face is about the up card's suit (round one) or its best suit (round two); after trump is called, about the trump suit. Faces clear when the up card is turned down and again when trump is called. Sometimes a face is a bluff, more often at harder levels. You can pick a face for yourself at any of those times, or none; in pass-and-play each person picks their own. If your computer partner bids before you, you get a moment to show it a face first.</p><p><b>Faces sway bidding.</b> A partner's 😬 makes a computer player less ready to call trump, and 😏 more ready; strong hands and stick the dealer still call. Easy players ignore faces, Medium players read only their partner, and Hard players (and your partner) also read opponents, the other way round: an opponent's 😏 makes them warier. Faces never change how cards are played. Hint and Why? say when a face moved a call. Graduation games (and ranked games, when they come) never have table talk.</p>
 <h3>House rules</h3><p>Tables play these differently. Here's how they're set now:</p>
 <ul class="hr">${house.map(([n,v,id])=>`<li><span>${n}</span>${v}<button class="tbtn" data-go="${id}">Change</button></li>`).join('')}</ul>
 <p class="note">Rules vary from table to table. <a href="${RULES_LINK}" target="_blank" rel="noopener">Learn more: Bicycle's euchre rules</a> (opens a new page; some details there differ from this game).</p></div>`}
function openHow(){openSheet('How to play',howHtml());$('shB').querySelector?.('.how')}
// "Change" opens Play's Settings with that rule's control focused.
function goSetting(id){if(!/^opt(Target|Stick|Alone|Canadian|AceNoFace|Farmer|NoTrump|DefendAlone|Claim|TableTalk)$/.test(id))return;closeSheet();setMode('play');const st=$('settings');st.hidden=false;$('gear').setAttribute('aria-expanded','true');$(id).focus?.()}
$('shB').addEventListener('click',e=>{const b=e.target.closest&&e.target.closest('[data-go]');if(b)goSetting(b.dataset.go)});
function renderLearn(){
 const el=$('learn');
 if(!LS){el.innerHTML=dailyCard()+`<h2>Learn euchre</h2><p class="sub">Five short levels. Pass one to move on, or jump to whatever you need.</p><div class="lv how1"><div><b>How to play</b><p>The rules of this game in two minutes: the deal, trump, card order, scoring and your house rules.</p></div><button class="btn pri" data-how>Read</button></div>`+LV.map((l,i)=>{const b=S.learn[i];return `<div class="lv"><div><b>Level ${i+1}: ${l.t}</b><p>${l.d}</p><small>${b!=null?`Best: ${b} of ${l.n}${b>=l.pass?' · <span class="ok">Passed</span>':''}`:`${l.n} questions · pass with ${l.pass}`}</small></div><button class="btn ${b!=null&&b>=l.pass?'':'pri'}" data-lv="${i}">${b!=null?'Again':'Start'}</button></div>`}).join('')+(S.learn[4]>=LV[4].pass?'<div class="lv"><div><b>Graduation</b><p>Win a game to 10 against Easy opponents to graduate. Hints fade after two hands and stop after four.</p></div><button class="btn" data-play>'+ (S.graduated?'Play again':'Start graduation game')+'</button></div>':'');return}
 const L=LV[LS.l],q=LS.q;
 if(LS.i>=L.n){const ok=LS.right>=L.pass;el.innerHTML=`<div class="end"><p>Level ${LS.l+1}: ${L.t}</p><div class="big">${LS.right} / ${L.n}</div><p class="prompt">${ok?(LS.l<LV.length-1?'Passed! On to the next level.':'Passed! Now win a game to 10 against Easy opponents to graduate. Hints fade as you play.'):`You need ${L.pass} to pass. Try again?`}</p><div class="lbtns"><button class="btn" data-lv="${LS.l}">Try again</button>${ok&&LS.l<LV.length-1?`<button class="btn pri" data-lv="${LS.l+1}">Level ${LS.l+2}</button>`:''}${ok&&LS.l===LV.length-1?'<button class="btn pri" data-play>Start graduation game</button>':''}<button class="btn" data-home>All levels</button></div></div>`;return}
 const howLink='<button class="howl" data-how>Rules: How to play</button>';
 let body='',p='';const cls=c=>{if(!LS.done)return LS.sel.has(c.id)?'sel':'';const good=q.type==='legal'?q.ans.has(c.id):c.id===q.ans;return good?'good':LS.sel.has(c.id)?'bad':'fade'};
 if(q.type==='win'){p=`The first card played was ${cs(q.cards[0])}${q.cards[0].r==='J'&&q.cards[0].s===mate(q.t)?` (the left bower, so ${q.t} was led)`:''}. Tap the card that wins the trick.`;
  body=chip('Trump',q.t)+chip('Led',q.led);body=`<div class="chips">${body}</div><div class="crow">${q.cards.map((c,i)=>`<div class="cw">${face(c,'button',cls(c),LS.done?'disabled':'')}<span>${['1st','2nd','3rd','4th'][i]}</span></div>`).join('')}</div>`}
 else if(q.type==='suit'){p=`Which suit does the ${cs(q.card)} count as?`;
  body=`<div class="chips">${chip('Trump',q.t)}</div><div class="crow">${face(q.card,'div')}</div>`+(LS.done?'':`<div class="lbtns">${SUITS.map(s=>`<button class="btn ${red(s)?'red':''}" data-suit="${s}">${s} ${SN[s]}</button>`).join('')}</div>`)}
 else if(q.type==='legal'){p='Tap every card you are allowed to play, then Check.';
  body=`<div class="chips">${chip('Trump',q.t)}${chip('Led',q.led)}</div><div class="crow"><div class="cw">${face(q.lead,'div')}<span>Led card</span></div></div><div class="crow">${q.hand.map(c=>face(c,'button',cls(c),LS.done?'disabled':'')).join('')}</div>`+(LS.done?'':`<div class="lbtns"><button class="btn pri" data-chk>Check</button></div>`)}
 else if(q.choices){
  const partner=q.type==='partner';
  p=partner?(q.trick.length?'Partner called trump. Partner led '+cs(q.trick[0].c)+' and East played '+cs(q.trick[1].c)+'. West plays after you. Which card do you play?':'Partner called trump. You lead the first trick. Which card do you lead?'):
   q.kind==='stuck'?'Everyone passed twice up to you, the dealer. Choose trump to play with your partner.':(q.atNine?'Your team leads 9–0 in a game to 10. ':'')+'East deals. You have decided to order up. Bring your partner or go alone?';
  const card=partner?q.down:q.up;
  body='<div class="chips">'+(partner?chip('Trump',q.t):'')+'<span class="chip">'+(partner||q.kind==='stuck'?'Turned down':'Up card')+' '+cs(card)+'</span></div>'+
   (partner&&q.trick.length?'<div class="crow">'+q.trick.map(x=>'<div class="cw">'+face(x.c,'div')+'<span>'+NAMES[x.p]+'</span></div>').join('')+'</div>':'')+ // the trick so far, as cards
   '<div class="crow">'+sortH(q.hand,partner?q.t:null).map(c=>{
    if(!partner)return face(c,'div');
    const legalChoice=q.choices.some(o=>o.id===c.id);
    return face(c,'button',LS.done?(gradeChoice(q,c.id).ok?'good':'fade'):legalChoice?'':'dim',
     !LS.done&&legalChoice?'data-choice="'+c.id+'"':'disabled');
   }).join('')+'</div>';
  if(!partner&&!LS.done)body+='<div class="lbtns">'+q.choices.slice().sort((a,b)=>a.id.localeCompare(b.id)).map(o=>'<button class="btn" data-choice="'+o.id+'">'+o.label+'</button>').join('')+'</div>';
 }
 else{p=q.d===0?'You are the dealer. Pick it up, or pass?':team(q.d)===0?'Your partner is dealing. Order it up, or pass?':`${NAMES[q.d]} (an opponent) is dealing. Order it up, or pass?`;
  body=`<div class="chips">${chip('Up card',q.up.s)}<span class="chip">Dealer: <b>${NAMES[q.d]}</b></span></div><div class="crow"><div class="cw">${face(q.up,'div')}<span>Up card</span></div></div><div class="crow">${sortH(q.hand,q.t).map(c=>face(c,'div')).join('')}</div>`+(LS.done?'':`<div class="lbtns"><button class="btn pri" data-call="up">${q.d===0?'Pick it up':'Order it up'}</button><button class="btn" data-call="pass">Pass</button></div>`)}
 const fb=LS.done?`<div class="fb"><b class="${LS.ok?'y':'n'}">${LS.ok?'Right.':'Not quite.'}</b><p>${esc(LS.why)}</p>${q.type==='call'?`<div class="meter"><i style="left:${Math.max(2,Math.min(98,(q.ev+2)/4*100))}%"></i></div><div class="mlab"><span>Pass</span><span>Close call</span><span>Order up</span></div>`:''}</div><div class="lbtns"><button class="btn pri" data-next>${LS.i+1<L.n?'Next':'Finish'}</button></div>`:'';
 el.innerHTML=`<div class="dh"><span>Level ${LS.l+1} · ${L.t}</span><span>${howLink}<button class="tbtn" data-home>All levels</button></span></div><div class="prog"><i style="width:${LS.i/L.n*100}%"></i></div><p class="prompt">Question ${LS.i+1} of ${L.n}. ${p}</p>${body}${fb}`}
const sortH=(h,t)=>[...h].sort((a,b)=>{const ea=eff(a,t),eb=eff(b,t);return ea!==eb?(ea===t?-1:eb===t?1:SUITS.indexOf(ea)-SUITS.indexOf(eb)):val(b,t)-val(a,t)});
$('learn').addEventListener('click',e=>{
 const b=e.target.closest('button');if(!b)return;const d=b.dataset;
 if(d.how!=null)return openHow();
 if(d.daily!=null)return dailyAsk();
 if(d.dshare!=null)return openDailyShare();
 if(d.lv!=null)return startLevel(+d.lv);
 if(d.home!=null){LS=null;return renderLearn()}
 if(d.play!=null){LS=null;setMode('play');newGame(true);return}
 if(d.next!=null)return nextQ();
 if(!LS||LS.done)return;const q=LS.q;
 if(d.choice&&q.choices){const result=gradeChoice(q,d.choice);if(result.chosen)return answer(result.ok,explainChoice(q,result))}
 if(d.suit)return answer(d.suit===q.ans,whySuit(q.card,q.t));
 if(d.call){const up=d.call==='up',close=Math.abs(q.ev-TH)<.15,ok=close||up===(q.ev>=TH);return answer(ok,(close?'Close call: either choice is reasonable here. ':'')+whyCall(q))}
 if(d.chk!=null){const ok=LS.sel.size===q.ans.size&&[...LS.sel].every(i=>q.ans.has(i));return answer(ok,whyLegal(q))}
 if(d.id){if(q.type==='win'){LS.sel=new Set([d.id]);const w=q.cards.find(c=>c.id===q.ans);return answer(d.id===q.ans,whyWin(w,q.t,q.led))}
  if(q.type==='legal'){LS.sel.has(d.id)?LS.sel.delete(d.id):LS.sel.add(d.id);renderLearn()}}
});
/* ---------- Score: a scorekeeper for games played with real cards (#12, table mode) ---------- */
// The score is never stored, only the hands: each hand is who called, alone or not, and how it came out. Scores,
// the winner and undo all follow from that list, so they can't drift apart. A correction (#135) is an entry too,
// {adj:team, pts:+1 or -1}, so Undo takes it back like a hand; it isn't a deal, so the deal doesn't move.
// Players (#135): four optional names, in seat order around the table (Us, Them, Us, Them), and the seat that dealt
// the game's first hand (first, or null). The dealer of the hand being entered is first + the deals so far, so Undo
// moves the deal back with the hand, and a new game starts with the seat after the last dealer.
const blankKeeper=()=>({names:['Us','Them'],hands:[],wins:[0,0],at:null,target:10,players:['','','',''],next:null});
const kTarget=(k=keeper())=>TARGETS.includes(k.target)?k.target:10; // the Score tab's own points to win, set between games
let kWinSay=null; // the Score tab's win announcement, held until its last pip is uncovered
const keepPips=pipAnimator(t=>'kpc'+t,()=>schemeOf(kTarget(),S.cardPair),()=>{if(mode==='keeper')renderKeeper()},undefined,{px:64,moving:true}); // when a reveal ends (or is cut short): show the result; renderKeeper announces a held win
let KD={caller:null,alone:false}; // the hand being entered
function keeper(){if(!S.keeper||!Array.isArray(S.keeper.hands))S.keeper=blankKeeper();const k=S.keeper;
 if(!Array.isArray(k.players)||k.players.length!==4)k.players=['','','',''];const seat=x=>Number.isInteger(x)&&x>=0&&x<4; // older saves, or anything odd
 // Each hand keeps who dealt it (d); next is who deals the hand being entered (PR #151 review). A save from before kept
 // only the first dealer (first): its hands get their dealers from it, once.
 if(!('next' in k)){const f=seat(k.first)?k.first:null;let n=0;for(const h of k.hands)if(!kAdj(h)){if(f!=null&&!('d' in h))h.d=(f+n)%4;n++}k.next=f==null?null:(f+n)%4}delete k.first;
 if(!seat(k.next))k.next=null;for(const h of k.hands)if('d' in h&&!seat(h.d))delete h.d;
 return k}
const kAdj=h=>h.adj===0||h.adj===1; // a correction, not a deal
const kDeals=(k=keeper())=>k.hands.filter(h=>!kAdj(h)).length;
const kDealer=(k=keeper())=>k.next; // who deals the hand being entered
const pName=i=>cleanName(keeper().players[i])||`${kName(i%2)} ${i<2?1:2}`; // a seat: its player's name, else its team's and 1 or 2
const kName=t=>cleanName(keeper().names[t])||(t?'Them':'Us');
// points for one recorded hand: makers 1 for 3–4 tricks, 2 for a march (4 alone); defenders 2 for a euchre
function kPoints(h){if(kAdj(h))return {team:h.adj,pts:h.pts===-1?-1:1};const r=handScore(h.result==='march'?5:h.result==='made'?3:0,h.alone);return {team:r.makers?h.caller:1-h.caller,pts:r.pts}}
function kScore(k=keeper()){const sc=[0,0],T=kTarget(k);let over=-1;for(const h of k.hands){const x=kPoints(h);sc[x.team]+=x.pts;if(over<0&&sc[x.team]>=T)over=x.team}return {sc,over}}
function kLine(h,i,k){const x=kPoints(h),sc=kScore({hands:k.hands.slice(0,i+1),target:k.target}).sc,n=k.hands.slice(0,i+1).filter(e=>!kAdj(e)).length;
 if(kAdj(h))return `Correction: ${kName(x.team)} ${x.pts>0?'+1':'−1'}. ${sc[0]}–${sc[1]}`;
 const dl=h.d==null?'':` ${pName(h.d)} dealt.`;
 return `Hand ${n}:${dl} ${kName(h.caller)} called${h.alone?' alone':''}, ${h.result==='march'?'took all 5':h.result==='made'?'took 3 or 4':'euchred'}. ${kName(x.team)} +${x.pts}. ${sc[0]}–${sc[1]}`}
function renderKeeper(){
 const k=keeper(),{sc,over}=kScore(k),el=$('keeper');
 const pick=(v,cur,l)=>`<button class="kb${cur===v?' on':''}" data-k="${v}" aria-pressed="${cur===v}">${l}</button>`;
 const entry=over>=0&&keepPips.pending(sc)?`<p class="kwait">Uncovering the last points…</p>`:over>=0?`<div class="kover"><p class="kwin">${esc(kName(over))} win ${Math.max(...sc)}–${Math.min(...sc)}!</p><button class="btn pri" data-k="next">New game</button></div>`:
  `<h3 class="kh">Add a hand</h3>
   <p class="kdeal">Hand ${kDeals(k)+1}${kDealer(k)==null?'':` · ${esc(pName(kDealer(k)))} deals`} <button class="kmini" data-k="deal" aria-label="${kDealer(k)==null?'Choose the dealer':`Dealer: ${esc(pName(kDealer(k)))}. Move the deal to ${esc(pName((kDealer(k)+1)%4))}`}">${kDealer(k)==null?'Who deals?':'Next dealer'}</button></p>
   <p class="kq">Who called trump?</p><div class="krow">${pick('c0',KD.caller===0?'c0':null,esc(kName(0)))}${pick('c1',KD.caller===1?'c1':null,esc(kName(1)))}</div>
   <label class="kal"><input type="checkbox" id="kAlone" ${KD.alone?'checked':''}> Went alone</label>
   <p class="kq">How did it go for ${KD.caller==null?'the callers':esc(kName(KD.caller))}?</p>
   <div class="krow k3"><button class="kb" data-k="made" ${KD.caller==null?'disabled':''}>Took 3 or 4<small>+1</small></button><button class="kb" data-k="march" ${KD.caller==null?'disabled':''}>Took all 5<small>+${KD.alone?4:2}</small></button><button class="kb" data-k="euchre" ${KD.caller==null?'disabled':''}>Euchred<small>other team +2</small></button></div>`;
 const T=kTarget(k),tg=k.hands.length?`<p class="sub">For games with real cards. First to ${T} wins.</p>`:`<p class="sub">For games with real cards. First to:</p><div class="krow ktg" role="group" aria-label="Points to win">${TARGETS.map(t=>`<button class="kb${t===T?' on':''}" data-k="t${t}" aria-pressed="${t===T}">${t}</button>`).join('')}</div>`;
 el.innerHTML=`<h2>Scorekeeper</h2>${tg}
  <div class="kscore">${[0,1].map(t=>`<div class="kteam${over===t?' won':''}"><button class="kname" data-k="name${t}" aria-label="Rename ${esc(kName(t))}">${esc(kName(t))} <span aria-hidden="true">✎</span></button><span class="kn"><b>${sc[t]}</b><span class="pc kpc" id="kpc${t}" aria-hidden="true"></span></span><small>${k.wins[t]?`${k.wins[t]} game${k.wins[t]>1?'s':''} won`:'&nbsp;'}</small><span class="kadj"><button class="kmini" data-k="m${t}" aria-label="Correct the score: take a point from ${esc(kName(t))}" ${over>=0||sc[t]<=0?'disabled':''}>−1</button><button class="kmini" data-k="p${t}" aria-label="Correct the score: give ${esc(kName(t))} a point" ${over>=0?'disabled':''}>+1</button></span></div>`).join('')}</div>
  ${entry}
  <div class="krow kctl"><button class="btn" data-k="undo" ${k.hands.length?'':'disabled'}>${k.hands.length&&kAdj(k.hands[k.hands.length-1])?'Undo correction':'Undo last hand'}</button><button class="btn" data-k="reset" ${k.hands.length||k.wins[0]||k.wins[1]?'':'disabled'}>Start over</button></div>
  ${k.hands.length?`<h3 class="kh">Hands</h3><ul class="khist">${k.hands.map((h,i)=>`<li>${esc(kLine(h,i,k))}</li>`).reverse().join('')}</ul>`:''}
  <p class="note">Kept on this phone only. Pick the points to win before the first hand. ±1 corrects a score by a point, if a hand was entered wrong; Undo takes a correction back too. Scoring: 1 point for taking 3 or 4 tricks, 2 for all 5, 4 for all 5 alone; a euchre gives the other team 2.</p>`;
 keepPips.redraw();keepPips.sync(sc); // the cards: drawn as shown so far, then any new points uncovered
 if(over>=0&&!keepPips.pending(sc)&&el.innerHTML.includes('class="kwait"'))return renderKeeper(); // settled while drawing (a card setting changed): show the result now
 if(kWinSay&&mode==='keeper'&&!keepPips.pending(sc)){const a=kWinSay;kWinSay=null;if(over>=0)announce(a)}} // once, when the win shows
function keeperAct(v){
 const k=keeper();
 if(v==='c0'||v==='c1'){KD.caller=+v[1];renderKeeper();return}
 if(/^t\d+$/.test(v)){const t=+v.slice(1);if(TARGETS.includes(t)&&!k.hands.length){k.target=t;keepPips.reset();save();renderKeeper();announce(`Game to ${t}.`)}return} // only between games
 if(v==='deal'){if(kScore(k).over>=0)return;const d=kDealer(k),n=d==null?0:(d+1)%4;k.next=n;save();renderKeeper();announce(`${pName(n)} deals hand ${kDeals(k)+1}.`);return} // only the hand being entered: the hands before keep who dealt them
 if(/^[mp][01]$/.test(v)){const t=+v[1],d=v[0]==='p'?1:-1,{sc}=kScore(k);if(kScore(k).over>=0||d<0&&sc[t]<=0)return; // a correction: never below 0, never after the game is won
  k.hands.push({adj:t,pts:d});k.at=Date.now();const r=kScore(k);if(r.over>=0)k.wins[r.over]++;save();renderKeeper();
  if(r.over>=0){const w=`${kName(r.over)} win ${Math.max(...r.sc)} to ${Math.min(...r.sc)}.`;if(keepPips.pending(r.sc))kWinSay=w;else announce(w)}else announce(`Corrected: ${kName(0)} ${r.sc[0]}, ${kName(1)} ${r.sc[1]}.`);return}
 if(v==='made'||v==='march'||v==='euchre'){if(KD.caller==null||kScore(k).over>=0)return;
  k.hands.push({caller:KD.caller,alone:!!KD.alone,result:v,...(k.next!=null?{d:k.next}:{})});if(k.next!=null)k.next=(k.next+1)%4;k.at=Date.now();KD={caller:null,alone:false};
  const {sc,over}=kScore(k);if(over>=0)k.wins[over]++;save();renderKeeper();
  if(over>=0){const w=`${kName(over)} win ${Math.max(...sc)} to ${Math.min(...sc)}.`;if(keepPips.pending(sc))kWinSay=w;else announce(w)}else announce(`${kName(0)} ${sc[0]}, ${kName(1)} ${sc[1]}.`);return}
 if(v==='undo'){if(!k.hands.length)return;kWinSay=null;const was=kScore(k).over,gone=k.hands.pop();if(!kAdj(gone)&&gone.d!=null)k.next=gone.d; /* that hand's dealer deals it again */if(was>=0&&kScore(k).over<0)k.wins[was]=Math.max(0,k.wins[was]-1);save();renderKeeper();const {sc}=kScore(k);announce(`${kAdj(gone)?'Correction':'Last hand'} removed. ${kName(0)} ${sc[0]}, ${kName(1)} ${sc[1]}.`);return}
 if(v==='next'){kWinSay=null;keepPips.reset();/* k.next: the deal goes on round the table into the new game */k.hands=[];KD={caller:null,alone:false};save();renderKeeper();return}
 if(v==='reset'){ // in-page confirmation: browser dialogs can be blocked inside the artifact frame
  openSheet('Start over?',`<p>This clears both scores, the hand list and games won. Team names stay.</p><div class="rrow"><button class="btn pri" id="kReset">Clear scores</button><button class="btn" id="kKeep">Keep them</button></div>`);
  $('kReset').addEventListener('click',()=>{kWinSay=null;keepPips.reset();S.keeper={...blankKeeper(),names:keeper().names,target:keeper().target,players:keeper().players};KD={caller:null,alone:false};save();renderKeeper();sheetSel='#keeper [data-k="c0"]';sheetFrom=null;closeSheet();announce('Scores cleared.')});
  $('kKeep').addEventListener('click',closeSheet);return}
 if(v==='name0'||v==='name1'){
  openSheet('Team names',`${[0,1].map(t=>`<label class="rl" for="kn${t}">Team ${t+1}</label><input id="kn${t}" class="kin" maxlength="12" autocomplete="off" value="${esc(kName(t))}"><div class="kpl">${[t,t+2].map(i=>`<input id="kp${i}" class="kin" maxlength="12" autocomplete="off" aria-label="Team ${t+1}, player ${i<2?1:2} (optional)" placeholder="Player ${i<2?1:2} (optional)" value="${esc(cleanName(keeper().players[i]))}">`).join('')}</div>`).join('')}<p class="note">Players are for the deal: list them in seat order, so the deal goes Team 1 player 1, Team 2 player 1, Team 1 player 2, Team 2 player 2.</p><div class="rrow"><button class="btn pri" id="kSave">Save names</button></div><p class="note">Letters, numbers and spaces, up to 12 characters.</p>`);
  $('kSave').addEventListener('click',()=>{for(const t of [0,1])keeper().names[t]=cleanName($('kn'+t).value)||(t?'Them':'Us');for(let i=0;i<4;i++){const e=$('kp'+i);if(e)keeper().players[i]=cleanName(e.value)}save();renderKeeper();sheetFrom=null;closeSheet()}); // redraw first, so focus returns to the redrawn name button
  $('kn'+v[4]).focus?.()}}
$('keeper').addEventListener('click',e=>{const b=e.target.closest('[data-k]');if(!b||b.disabled)return;const fk=b.dataset.k;keeperAct(fk);if(!$('sheet').hidden)return; // a panel opened: its own focus stands
 const r=document.querySelector(`#keeper [data-k="${fk}"]`)||document.querySelector('#keeper [data-k="c0"]');if(r&&!r.disabled)r.focus()});
$('keeper').addEventListener('change',e=>{if(e.target.id==='kAlone'){KD.alone=e.target.checked;renderKeeper();$('kAlone')?.focus?.()}});

function setMode(m){const L=m==='learn',K=m==='keeper';$('game').hidden=L||K;$('info').hidden=L||K;$('learn').hidden=!L;$('keeper').hidden=!K;{const sc=document.querySelector('.sc');if(sc&&sc.style)sc.style.visibility=K?'hidden':''} // the play score doesn't apply to a real-cards game
 if(K)showSettings(false);$('gear').style&&($('gear').style.visibility=K?'hidden':''); // Settings are all Play's: New game there would wipe the Play game (PR #40 review)
 mode=m;if(m==='play'){const w=toPlay;toPlay=[];w.forEach(f=>f())}openGate();
 for(const [id,on] of [['tabPlay',!L&&!K],['tabLearn',L],['tabKeeper',K]]){$(id).classList.toggle('on',on);$(id).setAttribute('aria-selected',String(on))}
 if(L)renderLearn();if(K)renderKeeper();closeSheet();routeSync()}
$('tabPlay').addEventListener('click',()=>setMode('play'));
$('tabLearn').addEventListener('click',()=>setMode('learn'));
$('tabKeeper').addEventListener('click',()=>setMode('keeper'));
// Back (#123): the browser's or phone's Back closes what is on top, one thing at a time: an open panel (Stats,
// Players, a lesson's details...), then Settings, then Learn or Score back to Play, and only then leaves the page.
// Each thing open over the table adds one history entry; closing it any other way (its button, Escape, a tab) takes
// its entry back off, so Back never lands on something already closed. Focus goes back to the button that opened it.
// The game waits under whatever is open, as always (the pause gate above). Where history can't be used (a frame that
// refuses it), Back simply leaves, as before.
// One step of history at a time: while a step back is on its way, nothing else is pushed or stepped; when it lands,
// the page compares where it really is with what is open and takes the next step from there (#152 review). histN is
// always the entry the browser last reported, never a guess.
let hist=null,histN=0,histBusy=false,histQ=false,histIn=false;
const routeDepth=()=>(mode!=='play'?1:0)+($('settings').hidden?0:1)+($('sheet').hidden?0:1);
function routeSync(){if(hist&&!histIn&&!histQ&&!histBusy){histQ=true;queueMicrotask(routeFix)}} // after the whole change: Settings to Stats is one step, not a close and an open
function routeFix(){histQ=false;if(!hist||histIn||histBusy)return;const d=routeDepth();
 try{if(d>histN)while(histN<d)hist.pushState({eu:++histN},'');else if(d<histN){histBusy=true;hist.go(d-histN)}}catch(e){hist=null}} // never past the table's own entry: histN counts only entries above it
function routeBack(){ // close the top thing
 if(!$('sheet').hidden){closeSheet();return true}
 if(!$('settings').hidden){showSettings(false);$('gear').focus?.();return true}
 if(mode!=='play'){setMode('play');$('tabPlay').focus?.();return true}
 return false}
try{if(typeof history!=='undefined'&&history&&typeof history.pushState==='function'&&typeof history.go==='function'){
 hist=history;histN=(history.state&&history.state.eu)|0;if(histN&&!(history.length>histN)){histN=0;history.replaceState({eu:0},'')} // an entry claiming more than history holds: start over here // reloaded on an entry this page had added: step back down to the table's own entry, so no stale entry is left under it
 addEventListener('popstate',e=>{if(!hist)return;histN=(e&&e.state&&e.state.eu)|0;
  if(histBusy)histBusy=false; // our own step back has landed
  else{histIn=true;try{for(let i=0;i<3&&routeDepth()>histN;i++)if(!routeBack())break}finally{histIn=false}} // Back pressed
  routeSync()});
 routeSync()}}catch(e){hist=null}

function start(d){
 const gone=goneEras(); // a save (or a Claude page's copy) of an erased era is thrown away, never loaded (PR #153 review)
 try{const s=JSON.parse(localStorage.getItem('euchre1')||'null');if(s&&s._era&&gone.includes(s._era))localStorage.removeItem('euchre1');else if(s&&Array.isArray(s.score))Object.assign(S,s)}catch(e){}
 let saved=true,store=true;try{saved=localStorage.getItem('euchre1')!=null}catch(e){store=false} // no storage here: the Claude page's copy is all there is
 const stEra=S._era||null; // the stored save's era (none for a save from before eras, or no save)
 if((!store||saved&&(d&&d._era||null)===stEra)&&d&&Array.isArray(d.score)&&!(d._era&&gone.includes(d._era)))Object.assign(S,d); // a copy from another era (before an erase) is never taken back, even over a new save; none with no save (PR #153 review)
 resumeFrom=S.live&&typeof S.live==='object'?S.live:null;delete S.live; // checked when the hand is dealt (#122)
 hadSave=saved&&!!stEra;if(!S._era)S._era=saved&&typeof S.sid==='string'&&S.sid?'sid-'+S.sid:globalThis.crypto?.randomUUID?.()||Date.now().toString(36)+'-'+Math.floor((globalThis.performance?.now?.()||0)*1e3).toString(36); /* a save from before eras: from its own id, so every open tab agrees; never from the game's random stream, so deals stay the same */
 if(!LVL[S.diff])S.diff='medium';if(!S.stats||typeof S.stats.days!=='object')S.stats=blankStats();S.grades=cleanGrades(S.grades);if(S.graduated&&!S.stats.graduated)S.stats.graduated=1;if(!S.sid)S.sid=newKey().slice(0,16);if(!Array.isArray(S.learn))S.learn=[null,null,null];
 const R={...S,...(S.pending||{})};$('optStick').checked=R.stick;$('optAlone').checked=R.alone;$('optCanadian').checked=!!R.canadian;$('optTableTalk').checked=!!R.tableTalk;$('optAceNoFace').checked=!!R.aceNoFace;$('optFarmer').value=farmerForm(R);$('optNoTrump').checked=!!R.noTrump;$('optDefendAlone').checked=!!R.defendAlone;$('optClaim').checked=!!R.claim;$('optClaimShow').value=S.claimShow==='all'?'all':'out';cardOptions();$('optCardColors').value=S.cardColors==='br'?'br':'rb';$('optSound').checked=S.revealSound!==false;if(!isSpeed(S.speed))S.speed='normal';$('optSpeed').value=S.speed;if(!COACHING.includes(S.coaching))S.coaching='request';$('optCoaching').value=S.coaching;if(S.revealSound==null)S.revealSound=true;$('optDiff').value=LVL[R.diff]?R.diff:S.diff;$('optTarget').value=String(S.nextTarget??(TARGETS.includes(S.target)?S.target:10));targetNote();
 window.claude?.hot?.snapshot(()=>erased?{}:({_era:S._era,score:S.score,dealer:S.dealer,stick:S.stick,alone:S.alone,canadian:S.canadian,tableTalk:S.tableTalk,aceNoFace:S.aceNoFace,farmer:S.farmer,noTrump:S.noTrump,defendAlone:S.defendAlone,claim:S.claim,claimShow:S.claimShow,cardPair:S.cardPair,cardColors:S.cardColors,revealSound:S.revealSound,speed:S.speed,coaching:S.coaching,target:S.target,nextTarget:S.nextTarget,gameTo:S.gameTo,diff:S.diff,learn:S.learn,graduated:S.graduated,graduation:S.graduation,daily:S.daily,dailyOn:S.dailyOn,hand:S.hand,pending:S.pending,stats:S.stats,grades:S.grades,table:S.table,keeper:S.keeper,sid:S.sid,live:S.live,ended:S.ended})) // the hand in progress, to resume after a republish (#122);
 // A game that already reached its target was finished and counted before the page closed at its result screen
 // (#43): start the next game instead of dealing another hand at the winning score, counting nothing again.
 if(S.dailyOn&&S.dailyOn.finished)endDaily(); // closed on the daily result: its result is saved, so carry on with your own game
 else if(S.dailyOn&&S.dailyOn.between){const D=S.dailyOn;resumeFrom=null;if(D.between.dealer===S.dealer)S.dealer=(S.dealer+1)%4;delete D.between;save()} // reopened between two of the day's deals: nothing of the next one was seen, so the same try carries on with it
 else if(S.dailyOn&&resumeFrom&&dailyMatch(resumeFrom))dailyResume=true; // reopened in the middle of a daily hand: it carries on exactly, as the same try (#122); the saved hand is checked in full when it is dealt
 else if(S.dailyOn){resumeFrom=null;dailyPractice()} // reopened during the daily deal with no hand to carry on: the first try was already used, so this is practice, from the start at 0–0
 const E=S.ended;delete S.ended; // closed at a scored hand's result, before Next hand: the deal passes on once, as Next hand would
 if(!S.dailyOn&&Math.max(...S.score)>=gameTarget()){S.score=[0,0];S.graduation=null;startNextTarget();setGameTo();S.dealer=(S.dealer+1)%4;save()}
 else if(!S.dailyOn&&E&&E.hand===S.hand&&E.dealer===S.dealer){S.dealer=(S.dealer+1)%4;save()}
 render();run()}
window.claude?.hot?.ready?window.claude.hot.ready(start):start(window.claude?.hot?.data??{});
}
