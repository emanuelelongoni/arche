const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function entry(t, fragment, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3500)
  await page.goto(pathToFileURL('library/study/singular.html').href + '#' + fragment)
  return page
}

const read = page => page.getByRole('main').innerText()
const open = (page, heading) => page.getByText(heading).press('Enter')
async function back(page, note, link) {
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
  await page.getByRole('link', { name: link }).press('Enter')
  assert.ok(await note.evaluate(el => el === document.activeElement))
  assert.match(await note.inputValue(), /direction/)
}

for (const scripts of [true, false]) {
  test('try a single reading, visit the line problem and recover all three columns, scripts ' + scripts, async t => {
    const page = await entry(t, 'meter', scripts)
    const note = page.getByRole('textbox', { name: /meter/i })
    const cold = await read(page)
    assert.match(cold, /9, 12, 0/)
    assert.doesNotMatch(cold, /25u|3x . 4y/)
    if (scripts) assert.equal(await page.evaluate(() => window.find('25u')), false)
    await note.fill('Does the third direction matter?')
    await open(page, /Meter hint 1/)
    assert.doesNotMatch(await read(page), /3x . 4y/)
    const [rail] = await Promise.all([page.waitForEvent('popup'),
      page.getByRole('link', { name: /rail/i }).press('Enter')])
    await rail.waitForLoadState()
    assert.match(rail.url(), /rail\.html#line$/)
    await rail.close()
    await open(page, /Meter hint 2/)
    assert.doesNotMatch(await read(page), /25u/)
    await open(page, /Build the meter/)
    const answer = await read(page)
    assert.match(answer, /3x . 4y/)
    assert.match(answer, /φ ⊗/)
    assert.match(answer, /25u/)
    assert.match(answer, /−12, −16, 0/)
    await back(page, note, /Return to your meter/)
  })
}

for (const scripts of [true, false]) {
  test('enter at the basis challenge and vary the silent directions, scripts ' + scripts, async t => {
    const page = await entry(t, 'bases', scripts)
    const note = page.getByRole('textbox', { name: /bases/i })
    await note.fill('Does changing a silent direction affect the gain?')
    assert.doesNotMatch(await read(page), /25u|3x . 4y|25, 0/)
    await open(page, /Bases hint 1/)
    await open(page, /Bases hint 2/)
    assert.doesNotMatch(await read(page), /25, 0/)
    await open(page, /Compare the bases/)
    const proof = await read(page)
    for (const result of [/25, 0/, /Q D Pᵀ/, /−v/, /−u/, /perpendicular/, /s = 25/])
      assert.match(proof, result)
    assert.doesNotMatch(proof, /φ ⊗/)
    await back(page, note, /Return to your bases/)
  })
}

for (const scripts of [true, false]) {
  test('enter at the integer controls, diagnose the failed step and return, scripts ' + scripts, async t => {
    const page = await entry(t, 'grid', scripts)
    const note = page.getByRole('textbox', { name: /integer/i })
    await note.fill('Does this direction fit the grid?')
    assert.doesNotMatch(await read(page), /3n|25u/)
    await open(page, /Grid hint 1/)
    await open(page, /Grid hint 2/)
    assert.doesNotMatch(await read(page), /3n/)
    await open(page, /Compare.*grid/)
    const proof = await read(page)
    for (const result of [/3n, −4n/, /a² . b²/, /n = 1/, /unit/]) assert.match(proof, result)
    assert.doesNotMatch(proof, /25u|φ ⊗/)
    await back(page, note, /Return to your integer/)
    await page.getByRole('link', { name: /original controls/ }).press('Enter')
    assert.match(page.url(), /#meter$/)
    await page.getByRole('radio', { name: /know dot products/i }).check()
    assert.doesNotMatch(await read(page), /9x . 12y/)
    assert.match(await read(page), /unit arrow/)
  })
}

for (const scripts of [true, false]) {
  test('inspect the proof with Enter without losing a private attempt, scripts ' + scripts, async t => {
    const page = await entry(t, 'bases', scripts)
    const note = page.getByRole('textbox', { name: /bases/i })
    await note.fill('What happens to the last direction?')
    await open(page, /Bases hint 2/)
    await open(page, /Sources and evidence/)
    const link = page.getByRole('link', { name: /proof guide/i })
    const visit = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(file => ({ file }))
    ])
    await link.press('Enter')
    const proof = await visit
    if (proof.tab) {
      await proof.tab.waitForLoadState()
      assert.match(proof.tab.url(), /singular\.md$/)
      assert.ok(await proof.tab.evaluate(() => window.opener === null))
      assert.match(await proof.tab.locator('body').innerText(), /inputSign/)
      await proof.tab.close()
    } else {
      assert.match(await require('node:fs/promises').readFile(await proof.file.path(), 'utf8'), /inputSign/)
    }
    assert.match(await note.inputValue(), /direction/)
    assert.ok(await link.evaluate(el => el === document.activeElement))
    assert.match(await read(page), /expand CᵀAB/i)
    assert.doesNotMatch(await read(page), /25u/)
  })
}
