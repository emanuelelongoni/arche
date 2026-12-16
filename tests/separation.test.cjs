const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/separation.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (page, term) => page.evaluate(t => window.find(t), term)

test('can the alarms ring together? Check both reversals and the finite rescue', async t => {
  const p = await open(t)
  assert.match(await read(p), /T₀.*T₁.*Hausdorff.*cofinite.*finite/s)
  const trial = p.getByRole('textbox', { name: /alarms and their overlap/ })
  await trial.fill('Try two different outsiders.')
  assert.equal(await find(p, 'finite union'), false)
  await reveal(p, /^Alarm hint 1/)
  assert.doesNotMatch(await read(p), /singletons/)
  await reveal(p, /^Alarm hint 2/)
  assert.equal(await find(p, 'finite union'), false)
  await reveal(p, /^Compare the alarms/)
  assert.match(await read(p), /only.*0.*finite union.*singletons.*finite intersection/is)
  await fits(p)
  await follow(p, /retry the alarms/i)
  assert.match(await trial.inputValue(), /two different/)
})

for (const scripts of [true, false]) {
  test('begin at a closed region, switch the quantifier and recover my proposal, scripts ' + scripts, async t => {
    const p = await open(t, '#shrink', scripts)
    await p.getByRole('radio', { name: /know open sets/i }).check()
    assert.doesNotMatch(await read(p), /wiring/)
    const task = p.getByRole('region', {name: /closed region/i})
    assert.match(await task.innerText(), /closure.*regular.*normal.*T₁/is)
    const note = p.getByRole('textbox', {name: /shrink/i})
    await note.fill('Try taking the complement of the smaller open.')
    await reveal(p, /^Shrinking hint 1/)
    assert.doesNotMatch(await task.innerText(), /X ∖ cl/)
    await reveal(p, /^Shrinking hint 2/)
    await reveal(p, /^Compare the two directions/)
    assert.match(await task.innerText(), /X ∖ cl.*closed.*cl\(V\).*A.*T₁/s)
    await fits(p)
    await follow(p, /retry the shrink/i)
    assert.match(await note.inputValue(), /complement/)
  })
}

test('keep the matching indices through the finite subcover, then try two zones', async t => {
  const page = await open(t, '#compact')
  assert.match(await read(page), /Hausdorff.*compact.*finite subcover.*x ∉ K/is)
  const note = page.getByRole('textbox', {name: /compact/i})
  await note.fill('Does a union work on each side?')
  await reveal(page, /^Cover hint 1/)
  assert.equal(await find(page, 'same index'), false)
  await reveal(page, /^Cover hint 2/)
  await reveal(page, /^Build both alarms/)
  assert.match(await read(page), /intersection.*union.*same index.*K = ∅.*closed/is)
  assert.equal(await find(page, 'repeat the construction'), false)
  await follow(page, /try two zones/i)
  await reveal(page, /^Zone hint 1/)
  await reveal(page, /^Zone hint 2/)
  await reveal(page, /^Check two zones/)
  assert.match(await read(page), /repeat the construction.*normal.*closure/is)
  await fits(page)
  await follow(page, /return to the compact/i)
  assert.match(await note.inputValue(), /union/)
})

for (const scripts of [true, false]) {
  test('a compact neighbourhood for the sensor, then resume the unfinished proof, scripts ' + scripts, async t => {
    const page = await open(t, '#sensor', scripts)
    const problem = page.getByRole('region', {name: /sensor/i})
    assert.match(await problem.innerText(), /compact neighbourhood.*open.*closure/is)
    const note = page.getByRole('textbox', {name: /sensor/i})
    await note.fill('Does the compact neighbourhood fit?')
    const [detour] = await Promise.all([page.waitForEvent('popup'), follow(page, /safe rectangle/i)])
    await detour.waitForLoadState()
    assert.match(detour.url(), /family.html#rectangle$/)
    await reveal(detour, /^Build the rectangle/)
    assert.match(await read(detour), /compact closure/i)
    await detour.close()
    assert.doesNotMatch(await problem.innerText(), /C ∖ O/)
    await reveal(page, /^Sensor hint 1/)
    await reveal(page, /^Sensor hint 2/)
    await reveal(page, /^Shrink for the sensor/)
    assert.match(await problem.innerText(), /C ∖ O.*Hausdorff.*N ∩ U.*closed.*compact/is)
    await follow(page, /resume the sensor/i)
    assert.match(await note.inputValue(), /neighbourhood fit/)
    await fits(page)
  })
}

test('follow the exact separation argument from a fresh study page', async t => {
  const page = await open(t)
  await follow(page, /start with a compact/i)
  assert.match(page.url(), /#compact$/)
  const note = page.getByRole('textbox', {name: /compact/i})
  await note.fill('Keep the labels.')
  assert.equal(await find(page, 'pointCompact'), false)
  await reveal(page, /^Sources and evidence/)
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [
    ['Alarm witnesses', /top\.sep\.cofinite\.witness/],
    ['Shrinking proof', /top\.sep\.point\.proof/],
    ['Two opens', /top\.sep\.compact\.proof/],
    ['Two teams', /top\.sep\.teams\.proof/],
    ['Sensor proof', /proves: top\.family\.shrink/],
    ['Printed argument', /B\.p047-050\.finite-cover/],
    ['Lean source', /theorem pointCompact/],
    ['Import checks', /import Arche/],
    ['Proof guide', /M067\.q08/]
  ]) {
    const link = page.getByRole('link', {name: label, exact: true})
    const href = await link.getAttribute('href')
    assert.match(await readFile(new URL(href, page.url()), 'utf8'), expected)
  }
  await fits(page)
  await follow(page, /resume the compact/i)
  assert.equal(await note.inputValue(), 'Keep the labels.')
  assert.equal(await find(page, 'same index'), false)
})

test('finish regularity without opening the optional function-space application', async t => {
  const page = await open(t, '#sensor')
  const sensor = page.getByRole('region', {name: /sensor/i})
  await reveal(page, /^Shrink for the sensor/)
  assert.match(await sensor.innerText(), /shrinking rule.*regularity/is)
  assert.doesNotMatch(await sensor.innerText(), /compact-open topology/)
  await reveal(page, /^Optional application/)
  assert.match(await sensor.innerText(), /compact-open topology.*cl\(V\)/is)
  await fits(page)
})

for (const scripts of [true, false]) {
  test('closed complements are available at each direct entry, scripts ' + scripts, async t => {
    const page = await open(t, '#shrink', scripts)
    await page.getByRole('radio', { name: /know open sets/i }).check()
    for (const name of [/closed region/i, /only promise/i, /moving readings/i, /sensor/i]) {
      const section = page.getByRole('region', {name})
      assert.match(await section.innerText(), /closed.*complement.*open/is)
    }
    await reveal(page, /^Compare the alarms/)
    assert.match(await page.getByRole('region', {name: /chooses/i}).innerText(), /closed.*complement.*open/is)
    await fits(page)
  })
}
