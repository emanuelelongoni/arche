const $=i=>document.getElementById(i),el=(t,p={},...k)=>{const e=Object.assign(document.createElement(t),p);e.append(...k);return e};
const btn=(t,on,f,c='')=>{const b=el('button',{textContent:t,onclick:f,className:c});if(on!=null)b.setAttribute('aria-pressed',on);return b};

/* ---- the clock ---- */
const STOP=12; // quarters of an hour: three o'clock
const C={t:29,going:true,warned:false,kept:[]};
const hm=q=>`${Math.floor(q/4)||12}:${String(q%4*15).padStart(2,'0')}`;
// A case is {t, going, warned}. Each attempt: does it say that the person knows?
const shown=c=>c.going?c.t:STOP, right=c=>shown(c)===c.t;
const DEFS=[
 ['They believe it, and it is true.',right],
 ['… and they have a good reason to believe it.',c=>right(c)&&!c.warned],
 ['… and they do not infer it from anything false.',c=>right(c)&&!c.warned&&c.going],
 ['… and they could not easily have been wrong.',c=>right(c)&&!c.warned&&c.going]];
const why=(i,c)=>!right(c)?'It is not true.':i>0&&c.warned?'They were told that the clock had stopped, so looking at it is not a good reason.':i===2&&!c.going?'They take it that the clock is going, and that is false.':i===3&&!c.going?'A quarter of an hour earlier or later they would have been wrong.':'';
function face(q,x,label,dead){const a=q*7.5*Math.PI/180,m=q%4*90*Math.PI/180,p=(r,g)=>`${x+Math.sin(g)*r} ${112-Math.cos(g)*r}`;let s=`<circle cx="${x}" cy="112" r="88" fill="var(--pale)" stroke="currentColor" stroke-width="5"/>`;
 for(let i=0;i<12;i++){const g=i*Math.PI/6;s+=`<path d="M${p(i%3?76:68,g)}L${p(82,g)}" stroke="currentColor" stroke-width="${i%3?2:5}"/>`}
 return s+`<path d="M${x} 112L${p(46,a)}" stroke="currentColor" stroke-width="8"/><path d="M${x} 112L${p(68,m)}" stroke="currentColor" stroke-width="5"/><circle cx="${x}" cy="112" r="7" fill="${dead?'var(--c2)':'currentColor'}"/><text x="${x}" y="236" text-anchor="middle" font-family="Jost,sans-serif" font-size="20" fill="currentColor">${label}</text>`}
function know(){const c=C;$('t').value=c.t;$('tl').textContent=`The time is ${hm(c.t)}. Move it.`;$('t').setAttribute('aria-valuetext',hm(c.t));
 $('clock').innerHTML=face(shown(c),110,'on the station clock',!c.going)+face(c.t,330,'the time');$('clock').setAttribute('aria-label',`The station clock shows ${hm(shown(c))}. The time is ${hm(c.t)}.`);
 $('state').replaceChildren(btn(c.going?'The clock is going':'The clock stopped at 3:00',!c.going,()=>{c.going=!c.going;know()}),btn(c.warned?'They were told: “It has stopped”':'Nobody has said anything about the clock',c.warned,()=>{c.warned=!c.warned;know()}));
 $('ks').textContent=`They look up, read ${hm(shown(c))}, and believe it. ${right(c)?(c.going?'It is true.':'It is true, though the clock has not moved for days.'):'It is false.'}`;
 const old=c.kept.find(k=>same(k,c)),v=old?.v;
 $('verdict').replaceChildren(...[['They knew',1],['They did not',0],['I cannot say',2]].map(([t,x])=>btn(t,v===x,()=>{if(old)old.v=x;else c.kept.push({t:c.t,going:c.going,warned:c.warned,v:x});know()})));
 const out=DEFS.map(([,f])=>f(c)),bad=v===0||v===1?out.map(o=>o!==(v===1)):[];
 $('defs').replaceChildren(...DEFS.map(([t],i)=>{const d=el('div',{className:'def'+(out[i]?'':' no')+(bad[i]?' clash':'')},el('b',{textContent:t}),el('i',{textContent:out[i]?'knows':'does not'}));const w=why(i,c);if(w)d.append(el('small',{textContent:w}));return d}));
 const n=bad.filter(Boolean).length;$('clash').textContent=v==null?'':v===2?'That is an answer too. The attempts can wait until you find a case of which you are sure.':n?`You disagree with ${n===1?'one attempt':n===4?'all four attempts':n===2?'two attempts':'three attempts'}, marked in red. Then something has to give: the definition, or your judgement of this case. Philosophers have done both.`:'All four agree with you here. A case like this cannot tell them apart.';
 const T=el('table');$('kept').replaceChildren();if(c.kept.length){$('kept').append(el('tr',{},...['The time','The clock','You','1','2','3','4'].map(x=>el('th',{textContent:x}))));for(const k of c.kept){const r=el('tr',{},el('td',{textContent:hm(k.t)}),el('td',{textContent:(k.going?'going':'stopped')+(k.warned?', and they were warned':'')}),el('td',{textContent:['did not know','knew','cannot say'][k.v]}));DEFS.forEach(([,f])=>{const o=f(k);r.append(el('td',{textContent:o?'knows':'does not',className:k.v<2&&o!==(k.v===1)?'x':''}))});$('kept').append(r)}}
 const two=c.kept.some(k=>!k.going&&right(k)&&!k.warned);
 $('hunt').textContent=two?'That is the case that made the trouble: true, for a good reason, and still by luck. The third and the fourth attempt both deal with it. The next case sets them against each other.':c.kept.length?'Can you find a setting in which the second attempt says “knows” and the third does not?':'Nothing yet. Change the clock, then judge.';
 $('dog').hidden=!two}
const same=(a,b)=>a.t===b.t&&a.going===b.going&&a.warned===b.warned;
let dog=null;function dogs(){$('dogv').replaceChildren(...[['They knew',1],['They did not',0],['I cannot say',2]].map(([t,x])=>btn(t,dog===x,()=>{dog=x;dogs()})));
 $('dogs').textContent=dog==null?'':'The third attempt says that they knew: they did not infer it from anything false, they simply saw what looked like a dog. The fourth says that they did not: without the dog behind the hedge they would have believed the same, and been wrong. '+(dog===1?'You are with the third. The article named below counts that as the wrong result.':dog===0?'You are with the fourth. But it has its own trouble: how easily is “easily”? There are cases in which somebody seems to know and could easily have been wrong.':'Then you may want to ask what makes luck so bad, before you ask how to keep it out.')}
$('t').oninput=e=>{C.t=+e.target.value;know()};know();dogs();

/* ---- the Moon ---- */
// worlds [m,k,h]: on the Moon, a king, Carthage destroyed. In fact 0,0,1.
const W=[];for(const h of [1,0])for(const m of [1,0])for(const k of [1,0])W.push([m,k,h]);
const FACT=[0,0,1],AS_IF=[1,0,1];
const CARDS=[['You are not on the Moon, or you are a king.',w=>!w[0]||!!w[1]],['You are a king.',w=>!!w[1]],['You are not on the Moon.',w=>!w[0]],['Carthage was destroyed.',w=>!!w[2]]];
const POS=['You are on the Moon.',w=>!!w[0]];
const keep=said=>W.filter(w=>POS[1](w)&&said.every(([i,a])=>CARDS[i][1](w)===a));
// the rule that decides the answer to card i after what was said
function duty(said,i){const L=keep(said),f=CARDS[i][1];if(L.every(f))return[true,'It follows from what you have said.'];if(!L.some(f))return[false,'It cannot be true together with what you have said.'];return[f(FACT),f(FACT)?'What you have said leaves it open, and it is true.':'What you have said leaves it open, and it is false.']}
let M=[],asked=null,seen=new Set();
function moon(){$('cards').replaceChildren(...CARDS.map(([t],i)=>{const b=btn(t,asked===i,()=>{asked=i;moon();$('grant').focus()});b.disabled=M.some(x=>x[0]===i);return b}));
 $('ask').hidden=asked==null;if(asked!=null)$('askt').textContent='“'+CARDS[asked][0]+'”';
 $('log').replaceChildren(el('li',{},el('b',{textContent:'“You are on the Moon.” Granted.'}),el('span',{textContent:'This is what you undertook.'})),...M.map(([i,a,note,ok])=>el('li',{},el('b',{textContent:`“${CARDS[i][0]}” ${a?'Granted':'Denied'}.`}),el('span',{textContent:note,className:ok?'':'bad'}))));
 const L=keep(M);$('world').replaceChildren(...W.map(w=>{const d=el('div',{className:L.includes(w)?'on':'off'});d.innerHTML=`<svg viewBox="0 0 90 34" role="img" aria-label="${w[0]?'on the Moon':'not on the Moon'}, ${w[1]?'a king':'no king'}, Carthage ${w[2]?'destroyed':'standing'}"><path d="M19 4a13 13 0 1 0 8 23A15 15 0 0 1 19 4Z" ${ink(w[0])}/><path d="M36 9l5 7 5-10 5 10 5-7v18H36Z" ${ink(w[1])}/><path d="${w[2]?'M64 28h22M66 28v-8l4 3v5M76 28v-12l4 4v8':'M64 28h22M66 28V11M75 28V11M84 28V11M63 10h24'}" fill="none" stroke="currentColor" stroke-width="3"/></svg>`;return d}));
 $('wt').textContent=L.length?`A crescent: you are on the Moon. A crown: you are a king. Columns: Carthage still stands. Dotted means not. ${L.length} of the 8 ways things could be ${L.length===1?'agrees':'agree'} with everything you have said.`:'Nothing agrees with everything you have said. You have contradicted yourself, and lost.';
 const k=M.findIndex(x=>x[0]===1&&x[3]);if(k>=0)seen.add(M[k][1]);
 const O=$('order');O.replaceChildren();
 if(seen.size===1)O.append(el('h3',{textContent:seen.has(true)?'So you are a king':'So you are not a king'}),el('p',{textContent:seen.has(true)?'Every answer kept to the rules, and now you have granted that you are a king. Begin again, and arrange the sentences so that you must deny it.':'Every answer kept to the rules. Begin again, and arrange the sentences so that you must grant that you are a king.'}));
 if(seen.size===2)O.append(el('h3',{textContent:'The same sentences in another order'}),el('p',{textContent:'By the same rules you had to grant that you are a king, and in another order to deny it. Is that a fault in the rules?'}),el('p',{textContent:'Burley did not think so. The game is not about what is true. It is about what you owe to what you have already said, and that depends on what you said first.'}),el('p',{textContent:'Kilvington thought otherwise. You ought to answer as you would if you were on the Moon. There you would still not be a king, so “You are not on the Moon, or you are a king” would be false there. Deny it, and deny the second as well, in whatever order they come.'}),el('p',{textContent:'So two people can defend the same false sentence without a contradiction and mean different things by defending it. One keeps their words together. The other imagines a world. Which of the two do you do when you say “Suppose that …”?'}))}
const ink=v=>v?'fill="currentColor"':'fill="none" stroke="currentColor" stroke-width="1.5" stroke-dasharray="3 3"';
function answer(a){const [d,n]=duty(M,asked),after=keep([...M,[asked,a]]);const ok=a===d;M.push([asked,a,ok?n:(d?'You had to grant this. ':'You had to deny this. ')+n+(after.length?' You have not contradicted yourself, but you have broken a rule.':''),ok]);asked=null;moon()}
$('grant').onclick=()=>answer(true);$('deny').onclick=()=>answer(false);$('again').onclick=()=>{M=[];asked=null;moon()};moon();

/* ---- Mill ---- */
const VO=['Mill himself','His critics','The Epicureans'];
// [text, voices that fit, comment]
const S=[
 ['Now, such a theory of life excites in many minds, and among them in some of the most estimable in feeling and purpose, inveterate dislike.',[0],'Mill, and he speaks well of those who dislike his view. He is reporting that they dislike it, not that they are right.'],
 ['To suppose that life has (as they express it) no higher end than pleasure—no better and nobler object of desire and pursuit—they designate as utterly mean and grovelling; as a doctrine worthy only of swine …',[1],'The critics. “As they express it” and “they designate” say so. The words stand in Mill’s book, and he rejects them.'],
 ['When thus attacked, the Epicureans have always answered, that it is not they, but their accusers, who represent human nature in a degrading light;',[2],'The Epicureans. “Have always answered, that” hands them the word.'],
 ['since the accusation supposes human beings to be capable of no pleasures except those of which swine are capable.',[2,0],'This is still the Epicureans’ answer, since the sentence runs on. But Mill makes it his own in what follows, so one can also hear him in it.'],
 ['If this supposition were true, the charge could not be gainsaid, but would then be no longer an imputation …',[0],'Mill. He weighs the answer himself now. He does not say that the supposition is true: “if” and “were”.'],
 ['Human beings have faculties more elevated than the animal appetites, and when once made conscious of them, do not regard anything as happiness which does not include their gratification.',[0],'Mill, without any “if” or “they say”. This is a claim that he must answer for.'],
 ['I do not, indeed, consider the Epicureans to have been by any means faultless in drawing out their scheme of consequences from the utilitarian principle.',[0],'Mill, and here he steps away from his allies. That he borrowed their answer does not mean that he accepts all they said.']];
let now=0;const V=S.map(()=>null);
function mill(){$('mill').replaceChildren(...S.flatMap(([t,ok],i)=>{const go=()=>{now=i;mill()},s=el('span',{textContent:t,tabIndex:0,className:(i===now?'now ':'')+(ok.includes(V[i])?'v'+V[i]:''),onclick:go,onkeydown:e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();go()}}});s.setAttribute('role','button');return[s,' ']}));
 $('who').replaceChildren(...VO.map((t,j)=>btn(t,V[now]===j,()=>{V[now]=j;mill()},V[now]===j?'':'k'+j)));
 const a=V[now],ok=S[now][1].includes(a),done=S.every((s,i)=>s[1].includes(V[i]));
 $('ms').replaceChildren(a==null?'Choose who thinks the marked sentence. Press any other sentence to mark it.':ok?S[now][2]:'Look again at who is said to think this. Is there an “as they express it”, a “have answered”, an “I”?');
 if(a!=null&&ok&&!done){const n=S.findIndex((s,i)=>!s[1].includes(V[i]));$('ms').append(' ',btn('Go on',null,()=>{now=n;mill()}))}
 $('miss').hidden=!done}
mill();
const PREM=[['Pleasure is always the same, whoever has it.',0,'Mill comes to something near this later, when he says that pleasures differ in kind. But the Epicureans point to something else: which pleasures people can have at all.'],
 ['People can enjoy nothing that a pig cannot enjoy.',1,'Yes. Without it, “pleasure is the highest end” does not yet say “live like a pig”. And who would want to be the one who believes it?'],
 ['Pigs do not live well.',0,'The critics may well think so. But the answer in the text is not about how well pigs live. It is about what people are supposed to be capable of.']];
let P=null,cut=false;
function prem(){$('prem').replaceChildren(...PREM.map(([t],i)=>btn(t,P===i,()=>{P=i;prem()})));$('prems').textContent=P==null?'':PREM[P][2];const ok=P===1;$('argbox').hidden=!ok;if(!ok)return;
 $('arg').replaceChildren(el('div',{textContent:'The utilitarian says: nothing but pleasure and freedom from pain is desirable as an end.'}),el('i',{textContent:'and'}),el('div',{className:'gap'+(cut?' out':''),textContent:'People can enjoy nothing that a pig cannot enjoy.'}),el('i',{textContent:cut?'does not give':'gives'}),el('div',{className:cut?'out':'',textContent:'So the utilitarian says: what is good enough for a pig is good enough for you.'}));
 $('take').textContent=cut?'Put it back':'Take the unsaid sentence away';
 $('argt').textContent=cut?'The insult no longer follows. The utilitarian may now say that reading, friendship and music are pleasures too. But a critic can ask a better question: is music worth more only because it gives more pleasure? If you say no, have you left the theory? Mill’s own answer comes in the next lines of the book: some kinds of pleasure are more valuable than others.':'With all of it in place, the first two sentences carry the third. This is our way of setting it out. Mill writes no such list.'}
$('take').onclick=()=>{cut=!cut;prem()};prem();
