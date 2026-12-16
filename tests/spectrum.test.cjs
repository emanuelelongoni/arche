const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', scripts = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled: scripts, offline: true,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/spectrum.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (page, term) => page.evaluate(t => window.find(t), term)

test('a point can report exactly one of two complementary signals', async t => {
  const p = await open(t)
  const note = p.getByRole('textbox', { name: /prime test/ })
  await note.fill('Does a prime see both?')
  assert.match(await read(p), /proper ideal.*D\(a\).*clopen/is)
  assert.equal(await find(p, 'absorb'), false)
  await reveal(p, /^Hint 1/)
  assert.doesNotMatch(await read(p), /e − e²/)
  await reveal(p, /^Hint 2/)
  assert.equal(await find(p, 'absorb'), false)
  await reveal(p, /^Check the prime test/)
  assert.match(await read(p), /e − e².*primality.*absorb.*clopen/is)
  await fits(p)
  await follow(p, /retry the prime test/i)
  assert.equal(await note.inputValue(), 'Does a prime see both?')
})

for (const scripts of [true, false]) {
  test('identify both projections and return from the ring split, scripts ' + scripts, async t => {
    const p = await open(t, '#fifteen', scripts)
    await p.getByRole('radio', { name: /know prime ideals/ }).check()
    const exercise = p.getByRole('region', {name: /two readers/})
    const note = p.getByRole('textbox', {name: /residue/})
    await note.fill('The ten belongs to which kernel?')
    assert.match(await exercise.innerText(), /10.*projections.*inverse.*primes/is)
    const [detour] = await Promise.all([p.waitForEvent('popup'), follow(p, /multiplying separately/i)])
    await detour.waitForLoadState()
    assert.match(detour.url(), /ring-splitting.html#question$/)
    await detour.close()
    await reveal(p, /^Residue hint 1/)
    await reveal(p, /^Residue hint 2/)
    assert.doesNotMatch(await exercise.innerText(), /10u \+ 6v/)
    await reveal(p, /^Compare the two readings/)
    assert.match(await exercise.innerText(), /10u \+ 6v.*1·u \+ 0·v = u.*0·u \+ 1·v = v.*10r.*6r.*kernel.*inverse.*D\(10\).*D\(6\)/is)
    await fits(p)
    await follow(p, /return to the residue/i)
    assert.equal(await note.inputValue(), 'The ten belongs to which kernel?')
  })
}

test('keep a counterproposal while testing the apparent converse', async t => {
  const p = await open(t,'#thickening')
  const note = p.getByRole('textbox',{name:/lift and repair/})
  await note.fill('Does every prime kill the defect?')
  assert.match(await read(p),/ℤ\/12ℤ.*ℤ\/6ℤ.*kernel.*lift.*idempotent/is)
  await reveal(p,/^Lift hint 1/)
  assert.equal(await find(p, '3² = 9'), false)
  await reveal(p,/^Lift hint 2/)
  assert.equal(await find(p, '3² = 9'), false)
  await reveal(p,/^Test the lift/)
  assert.match(await read(p), /6² = 0.*3² = 9.*D\(9\).*D\(3\)/is)
  await fits(p)
  await follow(p,/retry the lift/i)
  assert.equal(await note.inputValue(), 'Does every prime kill the defect?')
})

test('the general construction is optional and returns to a real unfinished calculation', async t => {
  const p = await open(t)
  const note = p.getByRole('textbox', {name:/residue/})
  await note.fill('Keep the order of the coordinates.')
  assert.equal(await find(p, 'Bézout'), false)
  await follow(p, /start with a clopen/i)
  assert.match(p.url(), /#reverse$/)
  await reveal(p,/^What may I quote/)
  assert.match(await read(p),/nilradical.*Bézout/is)
  await reveal(p,/^Converse hint 1/)
  await reveal(p,/^Converse hint 2/)
  assert.equal(await find(p, 'e = uaⁿ'), false)
  await reveal(p,/^Build a selector/)
  assert.match(await read(p), /V\(A\).*a \+ b = 1.*nilpotent.*e = uaⁿ.*ef = uv\(ab\)ⁿ = 0.*D\(e\) = U/is)
  await fits(p)
  await follow(p,/resume the two readers/i)
  assert.equal(await note.inputValue(), 'Keep the order of the coordinates.')
  assert.doesNotMatch(await read(p),/10u \+ 6v/)
})

test('each direct entry carries its own notation and optional evidence', async t => {
  const page = await open(t,'#fifteen',false)
  const section = name => page.getByRole('region',{name}).innerText()
  assert.match(await section(/two readers/), /orthogonal.*product.*zero/is)
  assert.match(await section(/whole truth/), /idempotent.*a² = a/is)
  assert.match(await section(/region choose/), /D\(a\).*prime.*omit/is)
  await reveal(page, /^Sources and evidence/)
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [
    ['Source map', /R\.p058-061\.spectrum/],
    ['Prime test', /ring\.spec\.partition\.proof/],
    ['Projections', /ring\.spec\.factors\.proof/],
    ['All primes', /ring\.spec\.readers\.proof/],
    ['Failed lift', /refutes: ring\.spec\.naive/],
    ['Converse', /ring\.spec\.realise\.proof/],
    ['Lean source', /theorem realise/],
    ['Import checks', /import Arche/],
    ['Proof guide', /M077\.q08/]
  ]) {
    const link = page.getByRole('link', {name: label, exact: true})
    assert.match(await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8'), expected)
  }
  await fits(page)
})
