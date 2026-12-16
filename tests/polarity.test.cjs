const assert = require('node:assert/strict')
const { readFile } = require('node:fs/promises')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.context().setOffline(true)
  await page.goto(pathToFileURL('library/study/polarity.html').href + fragment)
  assert.equal(await page.evaluate(() => matchMedia('(scripting: enabled)').matches), javaScriptEnabled)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')

async function resume(page, name, field, note) {
  await link(page, name)
  assert.ok(await field.evaluate(node => node === document.activeElement))
  assert.equal(await field.inputValue(), note)
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
}

for (const scripts of [true, false]) {
  test('read the key chart and recover all closed sets, scripts ' + scripts, async t => {
    const page = await open(t, '#keys', scripts)
    const field = page.getByRole('textbox', { name: /my keys/i })
    const note = 'I expect just the red key.'
    await field.fill(note)
    const chart = page.getByRole('table', { name: /opens/i })
    assert.match(await chart.innerText(), /Red\s+yes\s+no/i)
    assert.match(await chart.innerText(), /Blue\s+no\s+yes/i)
    assert.match(await chart.innerText(), /Master\s+yes\s+yes/i)
    assert.match(await read(page), /empty/i)
    assert.match(await read(page), /both round trips.*starting/i)
    assert.equal(await page.getByRole('link', { name: /proposal/i }).count(), 0)
    await reveal(page, /^Key hint 1/)
    await reveal(page, /^Key hint 2/)
    assert.doesNotMatch(await read(page), /\{M, R\}/)
    if (scripts) assert.equal(await page.evaluate(() => window.find('{M, R}')), false)
    await reveal(page, /^Compare the lists/)
    const result = await read(page)
    for (const keys of ['{M}', '{M, R}', '{M, B}', '{M, R, B}']) assert.ok(result.includes(keys))
    assert.match(result, /all four door sets/i)
    await link(page, /proposal/i)
    assert.match(page.url(), /#fld\.fixing\.shortcut$/)
    assert.match(await page.evaluate(() => document.activeElement.innerText), /both round trips/i)
    await resume(page, /revisit my keys/i, field, note)
  })
}

for (const scripts of [true, false]) {
  test('start with a relation and track both orders through the proof, scripts ' + scripts, async t => {
    const page = await open(t, '#comparison', scripts)
    const field = page.getByRole('textbox', { name: /my comparison/i })
    const note = 'Applying F may turn an inclusion around.'
    await field.fill(note)
    await page.getByRole('radio', { name: /know posets/i }).press('Space')
    assert.match(await read(page), /a R b/)
    assert.doesNotMatch(await read(page), /reflexive/)
    await reveal(page, /^Relation hint 1/)
    await reveal(page, /^Relation hint 2/)
    assert.doesNotMatch(await read(page), /FGF\(A\) ⊆ F\(A\)/)
    await reveal(page, /^Follow the two inequalities/)
    const result = await read(page)
    for (const equation of ['A ⊆ GF(A)', 'B ⊆ FG(B)', 'FGF(A) ⊆ F(A)', 'F(A) ⊆ FGF(A)',
      'GFG(B) = G(B)', 'GF(GF(A)) = GF(A)', 'F(A) ≤ B', 'FG(B) ≤ B']) assert.ok(result.includes(equation), equation)
    assert.match(result, /antisymmetry/i)
    await reveal(page, /^Read this as an adjunction/)
    assert.match(await read(page), /natural/i)
    await reveal(page, /^Go on to the triangles/)
    const triangles = await read(page)
    assert.match(triangles, /F\(A\) → FGF\(A\) → F\(A\)/)
    assert.match(triangles, /G\(B\) → GFG\(B\) → G\(B\)/)
    assert.match(triangles, /TTA → TA/)
    assert.match(triangles, /A → TA′/)
    assert.match(triangles, /TTA → TA′/)
    assert.match(triangles, /monad/i)
    await resume(page, /revisit my comparison/i, field, note)
  })
}

for (const scripts of [true, false]) {
  test('transfer to a different matching rule before returning to the keys, scripts ' + scripts, async t => {
    const page = await open(t, '#return', scripts)
    const field = page.getByRole('textbox', { name: /my readers/i })
    const note = 'One reader rules out their own book.'
    await field.fill(note)
    assert.match(await read(page), /own book/i)
    await reveal(page, /^Book hint 1/)
    await reveal(page, /^Book hint 2/)
    const help = await page.getByRole('region', { name: /read the whole pile/i }).innerText()
    assert.match(help, /x ∈ S/)
    assert.match(help, /x ∉ S/)
    assert.match(help, /X (is empty|= ∅)/)
    assert.doesNotMatch(help, /one name on|then a name outside/i)
    assert.doesNotMatch(await read(page), /every set of readers is closed/i)
    await reveal(page, /^Check the books/)
    const result = await read(page)
    assert.match(result, /every set of readers is closed/i)
    assert.match(result, /every set of books is closed/i)
    assert.match(result, /excluded middle/i)
    await resume(page, /revisit my readers/i, field, note)
    await link(page, /return to the key chart/i)
    assert.match(page.url(), /#keys$/)
  })
}

for (const scripts of [true, false]) {
  test('take the optional routes and inspect evidence by keyboard, scripts ' + scripts, async t => {
    const page = await open(t, '#comparison', scripts)
    const field = page.getByRole('textbox', { name: /my comparison/i })
    const note = 'I used closedness only going backwards.'
    await field.fill(note)
    await reveal(page, /^Follow the two inequalities/)
    await reveal(page, /^Inspect the evidence/)
    const proof = page.getByRole('link', { name: /group proof source/i })
    assert.equal(await proof.getAttribute('target'), '_blank')
    assert.equal(await proof.getAttribute('rel'), 'noopener')
    const download = page.waitForEvent('download')
    await proof.press('Enter')
    assert.match(await readFile(await (await download).path(), 'utf8'),
      /proves: grp.order.galois-closed-elements-correspond/)
    await resume(page, /back to my comparison/i, field, note)
    for (const [label, expected] of [
      [/group proof guide/i, /grp.order.galois-closed-elements-correspond/],
      [/finite extension diagram/i, /longer checklist/],
      [/tower of finite fields/i, /Which field did you see/i],
      [/order lemmas/i, /theorem triples/],
      [/Lean source/i, /theorem reflectClosed/],
    ]) {
      const target = page.getByRole('link', { name: label })
      assert.equal(await target.getAttribute('target'), '_blank')
      assert.equal(await target.getAttribute('rel'), 'noopener')
      const popup = page.waitForEvent('popup')
      await target.press('Enter')
      const guest = await popup
      await guest.waitForLoadState('domcontentloaded', { timeout: 2500 })
      assert.equal(await guest.evaluate(() => window.opener), null)
      assert.match(await guest.locator('body').innerText(), expected)
      await guest.close()
      await resume(page, /back to my comparison/i, field, note)
      assert.match(await read(page), /FGF\(A\) ⊆ F\(A\)/)
    }
  })
}
