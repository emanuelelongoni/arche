const $=(s,r=document)=>r.querySelector(s),$$=(s,r=document)=>[...r.querySelectorAll(s)];
const clamp=(x,a=0,b=1)=>Math.max(a,Math.min(b,x)),mix=(a,b,t)=>a+(b-a)*t,ease=t=>t*t*(3-2*t),seg=(p,a,b)=>ease(clamp((p-a)/(b-a)));
const T={};let cur=null,still=matchMedia('(prefers-reduced-motion: reduce)').matches;
let AC=null;const audio=()=>{AC=AC||new (window.AudioContext||webkitAudioContext)();AC.resume();return AC};
const trial=(id,o)=>{T[id]=o;o.el=$('#p-'+id);o.cv=$('canvas',o.el)};
const size=o=>{const c=o.cv,w=c.clientWidth,h=c.clientHeight,d=Math.min(2,devicePixelRatio||1);if(c.width!==Math.round(w*d)||c.height!==Math.round(h*d)){c.width=Math.round(w*d);c.height=Math.round(h*d);o.dirty=true}o.w=w;o.h=h;o.d=d;const n=w<861,x0=n?22:Math.max(w*.46,w*.04+590);o.r=n?{x:26,y:56,w:w-52,h:h-88}:{x:x0,y:h*.13,w:w-x0-Math.max(24,w*.035),h:h*.74};o.narrow=n};
// Where one is: whole numbers while a section is being read, in between while the next one comes up.
const progress=o=>{const s=o.st||=$$('.stop',o.el),H=innerHeight,n=o.narrow,on=n?.97:.93,off=n?.62:.30;let i=0;for(let k=1;k<s.length;k++)if(s[k].getBoundingClientRect().top<H*on)i=k;if(!i){o.q=clamp(-s[0].getBoundingClientRect().top/Math.max(1,s[0].offsetHeight-H));return 0}const b=s[i].getBoundingClientRect(),u=clamp((H*on-b.top)/(H*(on-off)));o.q=u<1?0:clamp((H*off-b.top)/Math.max(1,b.height-H*(1-off)));return i-1+u};
// How many pixels a marked sentence has passed the reading line; negative while it is still to come.
const past=(o,id)=>{const e=(o.an||={})[id]||=$('[data-at='+id+']',o.el);return innerHeight*(o.narrow?.8:.58)-e.getBoundingClientRect().top};
// A word on the picture that says what can be done there, until it has been done once.
const used={};const hint=(g,key,txt,x,y,al,col,font,align='center')=>{if(used[key])return;g.save();g.globalAlpha=al*(still?.85:.62+.25*Math.sin(performance.now()/500));g.fillStyle=col;g.font=font;g.textAlign=align;g.fillText(txt,x,y);g.restore()};
const show=()=>{const id=(location.hash.slice(1)||'start');$$('main>*').forEach(a=>a.hidden=a.id!=='p-'+id);if(!$('#p-'+id))$('#p-start').hidden=false;cur=T[id]||null;document.body.dataset.style=$('#p-'+id)?.dataset.style||'home';scrollTo(0,0);if(cur&&!cur.ready){size(cur);cur.setup();cur.ready=true}window.stopSound&&stopSound()};
addEventListener('hashchange',show);
const loop=t=>{if(cur){size(cur);cur.p=progress(cur);cur.draw(cur.p,t/1000,cur)}requestAnimationFrame(loop)};
