const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({
    javaScriptEnabled, offline: true, viewport: { width: 320, height: 720 },
  })
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/mirror.html').href + fragment)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

test('start with a pair of reversible moves and recover a map on every word', async t => {
  const page = await open(t)
  assert.match(await read(page), /xyy⁻¹x/)
  assert.match(await read(page), /yxy⁻¹ = x⁻¹/)
  const field = page.getByRole('textbox', { name: /my prediction/i })
  await field.fill('Will the inverse be forced?')
  assert.equal(await page.evaluate(() => window.find('n + 2')), false)
  await reveal(page, /^First hint.*line/i)
  assert.doesNotMatch(await read(page), /n \+ 2/)
  await reveal(page, /^Second hint.*line/i)
  assert.doesNotMatch(await read(page), /n \+ 2/)
  await reveal(page, /^Build the map/i)
  const solution = await read(page)
  assert.match(solution, /n \+ 2/)
  assert.match(solution, /V\(uv\)/)
  assert.match(solution, /Φ ∘ j/)
  assert.match(solution, /empty word/)
  assert.match(solution, /normal closure/)
  await link(page, /return to my prediction/i)
  assert.ok(await focused(field))
  assert.equal(await field.inputValue(), 'Will the inverse be forced?')
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('enter with clock arithmetic alone, then recover the line, scripts ' + scripts, async t => {
    const page = await open(t, '#clock', scripts)
    const clock = page.getByRole('region', { name: /clock/i })
    const field = clock.getByRole('textbox', { name: /my settings/i })
    await field.fill('Is v constrained?')
    assert.match(await clock.innerText(), /yxy⁻¹ = x⁻¹/)
    await reveal(page, /^First hint.*clock/i)
    assert.doesNotMatch(await read(page), /2u/)
    await reveal(page, /^Second hint.*clock/i)
    assert.doesNotMatch(await read(page), /2 ≠ 0/)
    await reveal(page, /^Check the clock/i)
    const text = await clock.innerText()
    assert.match(text, /v \+ u − v \+ u/)
    assert.match(text, /2 ≠ 0/)
    assert.match(text, /0 or 2/)
    assert.match(text, /every v/i)
    assert.doesNotMatch(await read(page), /n \+ 2/)
    await link(page, /recover.*proof/i)
    await reveal(page, /^Build the map/i)
    await link(page, /resume my settings/i)
    assert.ok(await focused(field))
    assert.equal(await field.inputValue(), 'Is v constrained?')
    await link(page, /back to the line/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my prediction/i })))
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('skip word reminders and return from sets without revealing the solution, scripts ' + scripts, async t => {
    const page = await open(t, '', scripts)
    const field = page.getByRole('textbox', { name: /my prediction/i })
    await field.fill('Must I test every conjugate?')
    await page.getByRole('radio', { name: /already know/i }).press('Space')
    assert.doesNotMatch(await read(page), /word reminder/i)
    assert.match(await read(page), /yxy⁻¹ = x⁻¹/)
    const opening = page.waitForEvent('popup')
    await link(page, /visit.*folders/i)
    const other = await opening
    await other.getByRole('heading', { name: /one check per row/i }).waitFor()
    await other.close()
    await link(page, /resume my prediction/i)
    assert.ok(await focused(field))
    assert.equal(await field.inputValue(), 'Must I test every conjugate?')
    assert.doesNotMatch(await read(page), /n \+ 2/)
    await reveal(page, /^Inspect.*evidence/i)
    assert.match(await read(page), /Arche\.Mirror\.extension/)
    assert.ok(await fits(page))
  })
}

test('open the exact proofs, provenance, both solutions and counterexample offline', async t => {
  const page = await open(t)
  await reveal(page, /^Inspect.*evidence/i)
  for (const [name, pattern] of [
    ['Source map', /A\.p096-099\.prop-5-2/],
    ['Word proof', /Arche\.Mirror\.extension/],
    ['Single relation', /Arche\.Mirror\.descent/],
    ['Line solution', /Arche\.Mirror\.line/],
    ['Clock solution', /Arche\.Mirror\.clock/],
    ['the witness', /Arche\.Mirror\.obstruction/],
    ['Lean source', /theorem erasePair/],
    ['Public import', /#print axioms Arche.Mirror.clock/],
    ['Proof guide', /M049\/A.p092-095/],
  ]) {
    const arrival = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(download => ({ download }))
    ])
    await link(page, new RegExp('^' + name + '$', 'i'))
    const { tab, download } = await arrival
    if (tab) {
      assert.match(await tab.locator('body').innerText(), pattern)
      await tab.close()
    } else {
      let text = ''
      for await (const chunk of await download.createReadStream()) text += chunk
      assert.match(text, pattern)
    }
  }
  assert.doesNotMatch(await read(page), /n \+ 2/)
})
