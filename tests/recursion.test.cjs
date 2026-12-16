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
  await page.goto(pathToFileURL('library/study/recursion.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link',{ name }).press('Enter')
const field = (page, name) => page.getByRole('textbox',{ name })
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('one target works but the third tick defeats a universal claim', async t => {
  const p = await open(t)
  const note = field(p, /my dial/i)
  assert.ok(await p.getByRole('img', { name: /Ivy.*Oak.*Ash.*Ivy/ }).isVisible())
  await note.fill('Does the switch return too?')
  assert.equal(await p.evaluate(() => window.find('off, on, off, on')), false)
  await reveal(p, /^Dial hint 1/)
  await reveal(p, /^Dial hint 2/)
  assert.doesNotMatch(await read(p), /off, on, off, on/)
  await reveal(p, /^Check my dial/)
  assert.match(await read(p), /off, off, off.*off, on, off, on.*Ivy.*existence/s)
  await fits(p)
  await follow(p, /resume my dial/i)
  assert.equal(await note.inputValue(), 'Does the switch return too?')
  assert.ok(await note.evaluate(el => document.activeElement === el))
})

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

for (const known of [true, false]) {
  test('construct a single addition and resume after the chart detour, prior iteration ' + known, async t => {
    const p = await open(t,'#sum',known)
    if (known) await p.getByRole('radio', {name:/know iteration/i}).check()
    const note = field(p, /my sum/i)
    await note.fill('Does the iterator return a number or a function?')
    assert.match(await read(p), /ℕ.*s.*g.*A → C.*h.*C → C.*A × ℕ.*m.*n/s)
    assert.equal((await read(p)).includes('Basis and step'), !known)
    await reveal(p,/^Sum hint 1/)
    await reveal(p,/^Sum hint 2/)
    assert.doesNotMatch(await read(p), /off, on, off, on|w\(0\) = g/)
    await excursion(p,/visit the logbook/i,/evaluation\.html#point-first$/,/resume my sum/i,note)
    await reveal(p,/^Build the sum/)
    assert.match(await read(p), /w\(0\) = g.*w\(s.*h.*u\(a, n\).*w\(n\)\(a\).*rival.*u.*unique/s)
    assert.match(await read(p), /id.*s.*add\(m, 0\).*add\(m, s.*m \+ n.*add\(4, 2\) = 6/s)
    await fits(p)
  })
}

test('enter at Smith’s sketch, check both composites and return to numeral inputs', async t => {
  const p = await open(t,'#arrows')
  const note = field(p, /my diagram/i)
  await note.fill('Does cancellation require enough points?')
  assert.match(await read(p),/terminal.*z.*1 → N.*s.*N → N.*ev.*E × A → C.*A × N → C/s)
  assert.ok(await p.getByRole('img',{name:/A × N.*A × N.*g.*u.*h/}).isVisible())
  await reveal(p,/^Arrow hint 1/)
  await reveal(p,/^Arrow hint 2/)
  assert.doesNotMatch(await read(p), /T\(s.*w\)|w\(0\) = g/)
  await reveal(p,/^Complete the diagram/)
  assert.match(await read(p), /g′.*h′.*T\(w\).*X × A.*A × N.*rival.*unique/s)
  assert.match(await read(p), /numeral.*m \+ n.*classifier/s)
  await fits(p)
  await follow(p,/return to my diagram/i)
  assert.equal(await note.inputValue(),'Does cancellation require enough points?')
})

test('start with a printout, return from M022, and take the third tick back to Ivy', async t => {
  const p = await open(t,'#stage',false)
  const note = field(p, /my stage/i)
  await note.fill('Does East come back on?')
  assert.match(await read(p),/West.*East.*Centre.*on, on, off.*third/s)
  await excursion(p,/try the programme/i,/cues\.html#programme$/,/resume my stage/i,note)
  await reveal(p,/^Stage hint 1/)
  await reveal(p,/^Stage hint 2/)
  assert.doesNotMatch(await read(p),/off, off, on/)
  await reveal(p,/^Play the cue/)
  assert.match(await read(p),/unique.*off, off, on.*on, on, off.*off, off, on.*Ivy/s)
  await fits(p)
  await follow(p,/back to my dial/i)
  assert.ok(await field(p,/my dial/i).evaluate(el => document.activeElement === el))
})

test('start with the addition laws alone and no transposition proof', async t => {
  const p = await open(t,'#numerals')
  const note = field(p,/my numeral/i)
  await note.fill('Do I need all points to be numerals?')
  assert.match(await read(p),/\[0\] = z.*\[m\].*\[n\].*\[m \+ n\]/s)
  await reveal(p,/^Numeral hint 1/)
  await reveal(p,/^Numeral hint 2/)
  assert.doesNotMatch(await read(p),/T\(g′\) =/)
  await reveal(p,/^Check the numerals/)
  assert.match(await read(p),/one arrow 1 → 1.*triangle.*square.*induction/s)
  await fits(p)
  await follow(p,/resume my numeral/i)
  assert.ok(await note.evaluate(el => document.activeElement === el))
})

test('inspect the exact proof and provenance without revealing a worked answer', async t => {
  const p = await open(t)
  const note = field(p,/my diagram/i)
  await note.fill('Which projection survives?')
  assert.equal(await p.evaluate(() => window.find('Arche.Recursion')),false)
  await reveal(p,/^Sources and evidence/)
  for (const [name, pattern] of [
    ['Dial witness', /Arche\.Recursion\.dial/], ['Addition proof', /Arche\.Recursion\.addition/],
    ['Arrow proof', /Arche\.Recursion\.parameter/], ['Numeral solution',/Arche\.Recursion\.numeralPoint/],
    ['Stage solution',/Arche\.Recursion\.stageFor/], ['Smith 102',/Definition 102/],
    ['Smith 128',/Theorem 128/], ['Lean source',/theorem parameter/],
    ['Import test',/axioms Arche.Recursion.numbers/], ['Proof guide',/M023\/S.p250-253/]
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
  }
  await fits(p)
  await follow(p,/resume my diagram/i)
  assert.equal(await note.inputValue(),'Which projection survives?')
  assert.doesNotMatch(await read(p),/off, on, off, on/)
})
