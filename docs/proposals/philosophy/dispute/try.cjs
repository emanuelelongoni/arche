const {chromium}=require('playwright');(async()=>{const b=await chromium.launch();for(const w of [1280,390]){const p=await b.newPage({viewport:{width:w,height:1000}});p.on('pageerror',e=>console.log('ERR',e.message));await p.goto('file://'+__dirname+'/index.html');
const say=async(q)=>{await p.click(q)};await p.screenshot({path:`/tmp/d-${w}-0.png`});
await p.click('#ear > div:nth-child(1) button:nth-child(2)');await p.click('#ear > div:nth-child(2) button:nth-child(2)');
for(const k of [1,2,3,4,5]){await p.click(`#claims li:nth-child(${k}) button`);console.log(k,await p.$$eval('.case.on',x=>x.map(e=>e.title)))}
await p.click('#claims li:nth-child(2) button');
for(let i=1;i<=4;i++)await p.click(`#tests .item:nth-child(${i}) button:nth-child(${[1,1,1,1][i-1]})`);
for(let i=0;i<4;i++){await p.click(`#pass span:nth-of-type(${i+1})`);await p.click(`#passdo button:nth-of-type(${i+1})`)}
await p.waitForTimeout(900);console.log(await p.evaluate(()=>[document.documentElement.scrollWidth,innerWidth,document.body.scrollHeight]));console.log(await p.textContent('#testsum'),await p.innerText('#ledger'));
await p.screenshot({path:`/tmp/d-${w}.png`,fullPage:true})}await b.close()})()
