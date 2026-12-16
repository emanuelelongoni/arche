const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ offline: true, javaScriptEnabled,
    viewport: { width: 320, height: 720 } })
  page.setDefaultTimeout(2500)
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  await page.goto(pathToFileURL('library/study/fixing.html').href + '#' + anchor)
  return page
}
const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const note = (page, name) => page.getByRole('textbox', { name })
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('try the product first, inspect both directions and recover the two bounds', async t => {
  const page = await open(t, 'diamond')
  const work = note(page, /product and diagram/i)
  await work.fill('Only the identity?')
  assert.match(await read(page), /r² = 2.*i² = −1.*ri.*intersection.*compositum/s)
  await reveal(page, /^Diagram hint 1/)
  await reveal(page, /^Diagram hint 2/)
  assert.doesNotMatch(await read(page), /1, 3\}|σ₃ fixes ri/)
  await reveal(page, /^Read the diagram/)
  assert.match(await read(page), /ζ⁴ = −1.*ℚ\(ri\).*1, 3\}.*intersection.*compositum/is)
  await fits(page)
  await follow(page, /resume my diagram/i)
  assert.equal(await work.inputValue(), 'Only the identity?')
})
for (const scripts of [true, false]) {
  test('exercise 5.3 keeps the disputed label separate, scripts ' + scripts, async t => {
    const page = await open(t, 'one', scripts)
    const work = note(page, /degree and index/i)
    await work.fill('Must I be normal?')
    assert.doesNotMatch(await read(page), /second blue|one-dimensional|σ₃ fixes ri/)
    await reveal(page, /^One hint 1/)
    await reveal(page, /^One hint 2/)
    assert.doesNotMatch(await read(page), /second blue|k⁻¹/)
    await reveal(page, /^Solve both/)
    assert.match(await read(page), /1 = kv.*k⁻¹.*coset.*normal/is)
    await reveal(page, /^Audit/)
    assert.match(await read(page), /second blue.*2.*3.*quotient group.*converses/is)
    await fits(page)
    await follow(page, /resume my two tests/i)
    assert.equal(await work.inputValue(), 'Must I be normal?')
  })
}
for (const scripts of [true, false]) {
  test('challenge the round trip, return from order theory, scripts ' + scripts, async t => {
    const page = await open(t, 'order', scripts)
    const work = note(page, /reversal/i)
    await work.fill('Can both maps forget everything?')
    assert.match(await read(page), /y ≤ f\(x\).*x ≤ g\(y\).*g\(f\(x\)\) = x.*f\(g\(y\)\) = y/s)
    assert.doesNotMatch(await read(page), /constant map|σ₃ fixes ri/)
    await reveal(page, /^Order hint 1/)
    await reveal(page, /^Order hint 2/)
    assert.doesNotMatch(await read(page), /constant map|σ₃ fixes ri/)
    if (scripts) assert.equal(await page.evaluate(() => window.find('constant map')), false)
    await reveal(page, /^Test the round trip/)
    assert.match(await read(page), /Fix\(J\).*Fix\(I\).*constant map.*0.*1.*finite Galois/is)
    await fits(page)
    await follow(page, /proposal/i)
    assert.match(page.url(), /#fld\.fixing\.shortcut$/)
    assert.match(await page.evaluate(() => document.activeElement.innerText), /y ≤ f\(x\)/)
    const [other] = await Promise.all([page.waitForEvent('popup'), follow(page, /two bound tests/i)])
    await other.waitForLoadState()
    assert.match(other.url(), /order-return\.html.*#fixing$/)
    assert.equal(await other.evaluate(() => window.opener), null)
    await other.close()
    await follow(page, /resume my reversal/i)
    assert.equal(await work.inputValue(), 'Can both maps forget everything?')
    await follow(page, /back to the product/i)
    assert.match(page.url(), /#drawing$/)
  })
}
test('change the base on a direct entry and challenge the product again', async t => {
  const page = await open(t, 'base')
  const work = note(page, /new base/i)
  await work.fill('The full group still fixes only rationals?')
  assert.doesNotMatch(await read(page), /1, 5\}|σ₃ fixes ri/)
  await reveal(page, /^Base hint 1/)
  await reveal(page, /^Base hint 2/)
  await reveal(page, /^Change the base and/)
  assert.match(await read(page), /1, 5\}.*ℚ\(i\).*ri/is)
  await fits(page)
  await follow(page, /resume my base/i)
  assert.match(await work.inputValue(), /rationals/)
  await follow(page, /check the margin/i)
  await page.getByRole('radio', { name: /know the two/i }).check()
  assert.match(await read(page), /Aut\(E\/ℚ\)/)
  assert.doesNotMatch(await read(page), /σ₃ fixes ri/)
})
for (const scripts of [true, false]) {
  test('visit printed occurrences and proof evidence with the answer closed, scripts ' + scripts, async t => {
    const page = await open(t, 'diamond', scripts)
    await page.setViewportSize({ width: 1100, height: 800 })
    const work = note(page, /product and diagram/i)
    await work.fill('Check the product before opening the answer')
    await reveal(page, /^Diagram hint 1/)
    await reveal(page, /^Sources and evidence/)
    for (const [name, pattern] of [
      ['Source map', /Example 5\.35/],
      ['Exercise map', /F\.x5\.3\.answer/],
      ['Checklist', /Arche\.Fixing\.checklist/],
      ['Order witness', /Arche\.Fixing\.wrongReturn/],
      ['Bounds', /Arche\.Fixing\.twoBranches/],
      ['Base', /Arche\.Fixing\.changeBase/],
      ['Lean source', /theorem partners/],
      ['Import test', /#print axioms Arche\.Fixing\.allFields/],
      ['Proof guide', /M044\/F\.p116-119/]
    ]) {
      const link = page.getByRole('link', { name, exact: true })
      const arrival = Promise.race([
        page.waitForEvent('popup').then(tab => ({ tab })),
        page.waitForEvent('download').then(file => ({ file }))
      ])
      await link.press('Enter')
      const { tab, file } = await arrival
      if (tab) {
        await tab.waitForLoadState()
        assert.equal(await tab.evaluate(() => window.opener), null)
        assert.match(await tab.locator('body').innerText(), pattern)
        await tab.close()
      } else {
        const { readFile } = require('node:fs/promises')
        assert.match(await readFile(await file.path(), 'utf8'), pattern)
      }
      assert.equal(await work.inputValue(), 'Check the product before opening the answer')
      assert.doesNotMatch(await read(page), /σ₃ fixes ri/)
    }
    await fits(page)
  })
}
