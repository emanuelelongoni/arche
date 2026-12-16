const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, entry, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ offline: true, javaScriptEnabled, viewport: { width: 320, height: 700 } })
  page.on('request', r => assert.equal(new URL(r.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/indets.html').href + entry)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, label) => page.getByText(label).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripts of [true, false]) {
  test('test all the pairs before judging the triple, scripts ' + scripts, async t => {
    const page = await open(t, scripts ? '' : '#pairs', scripts)
    assert.match(await read(page), /k\(x, y\).*s = x \+ y.*pair.*three.*basis/is)
    const work = page.getByRole('textbox', { name: /pairs/ })
    await work.fill('The sum tells me the missing entry')
    await reveal(page, /^Pairs hint 1/)
    assert.doesNotMatch(await read(page), /V − U|W − U − V/)
    await reveal(page, /^Pairs hint 2/)
    assert.doesNotMatch(await read(page), /W − U − V/)
    await reveal(page, /^Compare the pairs/)
    assert.match(await read(page), /P\(X, X \+ Y\).*V − U.*V − U.*W − U − V.*0, 0, 1.*basis/s)
    assert.match(await read(page), /characteristic two/)
    await fits(page)
    await page.getByRole('link', {name: /Return to my pairs/}).press('Enter')
    assert.ok(await work.evaluate(el => el === document.activeElement))
    assert.match(await work.inputValue(), /missing entry/)
  })
}

for (const scripts of [true, false]) {
  test('enter directly with the new coefficient field, scripts ' + scripts, async t => {
    const page = await open(t, '#base', scripts)
    const panel = page.locator('#base')
    const work = panel.getByRole('textbox', { name: /coefficients/ })
    assert.match(await panel.innerText(), /k\(x, y\).*s = x \+ y.*k\(x\).*transcendental.*basis/s)
    await work.fill('Which coefficients may I use?')
    await reveal(page, /^Base hint 1/)
    assert.doesNotMatch(await read(page), /V − U − x|T − x/)
    await reveal(page, /^Base hint 2/)
    assert.doesNotMatch(await read(page), /V − U − x/)
    await reveal(page, /^Compare the coefficient/)
    assert.match(await panel.innerText(), /constant term.*−x/s)
    assert.match(await panel.innerText(), /T − x.*V − U − x.*transcendental.*K\(y\).*basis/s)
    await fits(page)
    await page.getByRole('link',{ name: /revisit the pairs/i }).press('Enter')
    assert.match(page.url(), /#pairs$/)
    await page.getByRole('link',{ name: /2 · Base/ }).press('Enter')
    assert.match(await work.inputValue(), /coefficients/)
  })
}

for (const scripts of [true, false]) {
  test('recover the two unknowns as roots without division by two, scripts ' + scripts, async t => {
    const page = await open(t, '#product', scripts)
    const panel = page.locator('#product')
    assert.match(await panel.innerText(), /k\(x, y\).*s = x \+ y.*p = xy.*k\(s, p\)/s)
    const work = panel.getByRole('textbox')
    await work.fill('Eliminate y from the data.')
    await reveal(page, /^Product hint 1/)
    await reveal(page, /^Product hint 2/)
    assert.doesNotMatch(await read(page), /U² − VU \+ W|T² − sT \+ p/)
    await reveal(page, /^Compare the two roots/)
    assert.match(await panel.innerText(), /x\(s − x\) = p.*x² − sx \+ p = 0.*y² − \(x \+ y\)y \+ xy = 0/s)
    assert.match(await panel.innerText(), /U² − VU \+ W.*0, 0, 1.*T² − sT \+ p.*coefficient.*algebraic/s)
    await reveal(page, /^Where does/)
    assert.match(await panel.innerText(), /Roman.*Babyloni.*Archē/s)
    await fits(page)
    await page.getByRole('link', {name: /cover one expression/i}).press('Enter')
    assert.match(page.url(), /#pairs$/)
    assert.match(await work.inputValue(), /Eliminate y/)
  })
}

for (const scripts of [true, false]) {
  test('visit each local record by keyboard with all three notes intact, scripts ' + scripts, async t => {
    const page = await open(t, '#pairs', scripts)
    const fields = await page.getByRole('textbox').all()
    assert.equal(fields.length, 3)
    const notes = ['Read back?', 'Check coefficient field', 'Which root?']
    for (const [i, field] of fields.entries()) await field.fill(notes[i])
    await reveal(page, /^What counts/)
    await reveal(page, /^Pairs hint 1/)
    await reveal(page, /^Inspect the/)
    for (const [name, path, text] of [
      [/how fractions/, /forced-maps\.html#fractions$/, /fraction/i],
      [/Source map/, /indets\.json$/, /F\.indets\.basis/],
      [/Lean proofs/, /Indets\.lean$/, /theorem counterexample/],
      [/Import checks/, /indets\.lean$/, /changeBase/],
      [/Reading guide/, /indets\.md$/, /M046/]
    ]) {
      const link = page.getByRole('link', {name})
      assert.equal(await link.getAttribute('target'), '_blank')
      assert.match(await link.getAttribute('rel'), /\bnoopener\b/)
      const [destination] = await Promise.all([page.waitForEvent('popup'), link.press('Enter')])
      await destination.waitForLoadState()
      assert.match(destination.url(), path)
      assert.match(await destination.locator('body').innerText(), text)
      assert.ok(await destination.evaluate(() => window.opener === null))
      await destination.close()
      assert.ok(await link.evaluate(el => el === document.activeElement))
      assert.deepEqual(await Promise.all(fields.map(f => f.inputValue())), notes)
      assert.match(await read(page), /recover y/)
      assert.doesNotMatch(await read(page), /W − U − V/)
    }
    await fits(page)
  })
}
