const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ offline: true, javaScriptEnabled,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/forget.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const field = (page, name) => page.getByRole('textbox', { name })
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

async function excursion(p, name, url, resume, note) {
  const before = await note.inputValue()
  const [tab] = await Promise.all([p.waitForEvent('popup'), follow(p, name)])
  await tab.waitForLoadState()
  assert.match(tab.url(), url)
  assert.ok(await tab.evaluate(() => document.getElementById(location.hash.slice(1)) !== null))
  await tab.close()
  await follow(p, resume)
  assert.ok(await note.evaluate(el => document.activeElement === el))
  assert.equal(await note.inputValue(), before)
}

for (const known of [false, true]) {
  test('try the same swap on states and instructions, familiar with actions ' + known, async t => {
    const p = await open(t)
    if (known) await p.getByRole('radio', { name: /know the action/i }).check()
    const note = field(p, /my switch/i)
    await note.fill('Does doing it twice suffice?')
    assert.equal((await read(p)).includes('Start with a lamp'), !known)
    assert.match(await read(p), /e.*p.*s\(e\) = p.*s\(p\) = e.*lift/s)
    assert.equal(await p.evaluate(() => window.find('faithful')), false)
    await excursion(p, /try two presses/i, /two-point-action\.html#prediction$/, /resume my switch/i, note)
    await reveal(p, /^Switch hint 1/)
    await reveal(p, /^Switch hint 2/)
    assert.doesNotMatch(await read(p), /faithful|s\(ee\) =/)
    await reveal(p, /^Test the swap/)
    assert.match(await read(p), /s\(ee\) = p.*s\(e\)s\(e\) = e.*faithful.*full/s)
    await fits(p)
  })
}

test('start with a given arrow and find the exact use of each inverse equation', async t => {
  const p = await open(t,'#inverse',false)
  const note = field(p,/my inverse/i)
  await note.fill('Where do we use the product rule?')
  await excursion(p,/try the round trips/i,/round-trips\.html#proof$/, /resume my inverse/i, note)
  await reveal(p,/^Inverse hint 1/)
  await reveal(p,/^Inverse hint 2/)
  assert.doesNotMatch(await read(p), /r\(f\(r\(x\)|s\(ee\) =/)
  await reveal(p,/^Check the ticket/)
  assert.match(await read(p), /r\(x[ ·]+y\).*r\(f\(r\(x\).*r\(x\).*r\(y\).*reflects isomorphisms/s)
  await fits(p)
})

test('enter at the marked diagram and calculate both paths and every return', async t => {
  const p = await open(t,'#marks',false)
  const note = field(p,/my marks/i)
  await note.fill('Does the mark go along for the ride?')
  assert.ok(await p.getByRole('img',{name:/S.*d.*S.*d.*S.*direct.*d/}).isVisible())
  assert.match(await read(p),/singleton.*U.*X.*E.*P/s)
  await reveal(p,/^Marks hint 1/)
  await reveal(p,/^Marks hint 2/)
  assert.doesNotMatch(await read(p), /s\(ee\) =|r\(f\(r\(x\)|P → E → E/)
  await reveal(p,/^Trace the marks/)
  assert.match(await read(p), /P → E → E.*E → E → E/s)
  const table = p.getByRole('table',{name:/comma/i})
  const cells = table.getByRole('cell')
  assert.deepEqual(await cells.allInnerTexts(), ['id, d','none','d','id'])
  assert.match(await read(p), /Type u.*Type \(u \+ 1\)/s)
  await fits(p)
  await follow(p,/resume my marks/i)
  assert.ok(await note.evaluate(el => document.activeElement === el))
})

test('bring a starting point and a step back from iteration', async t => {
  const p = await open(t,'#clock')
  const note = field(p,/my clock/i)
  await note.fill('Does the update have to preserve products?')
  assert.match(await read(p),/f\(a\) = b.*f.*j.*k.*f/s)
  await excursion(p,/try iteration/i,/recursion\.html#sum$/, /resume my clock/i, note)
  await reveal(p,/^Clock hint 1/)
  await reveal(p,/^Clock hint 2/)
  assert.doesNotMatch(await read(p), /r\(k\(y\)\) =|s\(ee\) =|P → E → E/)
  await reveal(p,/^Set the clocks/)
  assert.match(await read(p), /r\(b\) =.*r\(k\(y\)\) =.*j\(r\(y\)\).*s\(s.*identity/s)
  await fits(p)
  await follow(p,/revisit my switch/i)
  assert.ok(await field(p,/my switch/i).evaluate(el => document.activeElement === el))
  assert.equal(await note.inputValue(),'Does the update have to preserve products?')
})

test('inspect sources and proofs by keyboard without losing the open question', async t => {
  const p = await open(t,'#marks')
  const note = field(p,/my marks/i)
  await note.fill('Do we count both identities?')
  await reveal(p,/^Marks hint 1/)
  await reveal(p,/^Sources and evidence/)
  for (const [name, pattern] of [
    ['Smith 109', /Definition 109/], ['Smith 119', /Definition 119/],
    ['Group witness', /Arche\.Forget\.missing/], ['Ticket solution', /Arche\.Forget\.ticket/],
    ['Arrow table', /Arche\.Forget\.routes/], ['Clock solution', /Arche\.Forget\.phase/],
    ['Lean source', /theorem marked/], ['Import test', /axioms Arche.Forget.routes/],
    ['Proof guide', /M024\/S.p270-273/]
  ]) {
    const arriving = Promise.race([
      p.waitForEvent('popup').then(tab => ({ tab })),
      p.waitForEvent('download').then(download => ({ download }))
    ])
    await p.getByRole('link',{ name, exact:true }).press('Enter')
    const {tab,download} = await arriving
    if (tab) {
      assert.equal(await tab.evaluate(() => window.opener === null), true)
      assert.match(await tab.locator('body').innerText(),pattern)
      await tab.close()
    } else {
      let content = ''
      for await (const chunk of await download.createReadStream()) content += chunk
      assert.match(content,pattern)
    }
    assert.equal(await note.inputValue(),'Do we count both identities?')
  }
  await fits(p)
  await follow(p,/back to my marks/i)
  assert.ok(await note.evaluate(el => document.activeElement === el))
  assert.match(await read(p),/following ★/)
  assert.doesNotMatch(await read(p),/P → E → E/)
})

test('each direct exercise supplies its assumptions before its first hint', async t => {
  const p = await open(t,'#inverse')
  for (const [anchor, name, data] of [
    ['inverse',/return ticket/i,/f\(ab\).*U\(f\).*bijective.*isomorphism.*r.*homomorphism/s],
    ['marks',/starting light/i,/S = .*f\(ab\).*d.*singleton.*U\(f\).*E.*P/s],
    ['clock',/two clocks/i,/bijective.*f\(uv\).*f\(a\) = b.*s\(e\) = p.*s\(p\) = e/s]
  ]) {
    await p.goto(pathToFileURL('library/study/forget.html').href + '#' + anchor)
    const region = p.getByRole('region',{ name })
    assert.match(await region.innerText(),data)
    assert.ok((await region.boundingBox()).y < 100)
  }
})
