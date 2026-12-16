const {test} = require('node:test')
const assert = require('node:assert/strict')
const {pathToFileURL} = require('node:url')
const {chromium} = require('playwright')

async function open(t, entry = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({offline: true, javaScriptEnabled, viewport: {width: 320, height: 730}})
  page.setDefaultTimeout(3000)
  page.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  await page.goto(pathToFileURL('library/study/weights.html').href + entry)
  return page
}
const show = (region, name) => region.getByText(name).press('Enter')
const follow = (region, name) => region.getByRole('link', {name}).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('test the sum on a board of switches before choosing a rule', async t => {
  const p = await open(t)
  await follow(p, /test the switchboard/i)
  const task = p.getByRole('region', {name: /switchboard/i})
  assert.match(await task.innerText(), /finite.*continuous.*sum/is)
  assert.equal(await p.evaluate(() => window.find('half a unit')), false)
  const note = task.getByRole('textbox')
  await note.fill('Check each individual switch.')
  await show(task, /hint 1/i)
  assert.match(await task.innerText(), /singleton/i)
  assert.doesNotMatch(await task.innerText(), /half a unit/i)
  await show(task, /hint 2/i)
  assert.match(await task.innerText(), /half a unit/i)
  assert.doesNotMatch(await task.innerText(), /discontinuous/i)
  await show(task, /full solution/i)
  assert.match(await task.innerText(), /closed.*continuous.*finite.*zero.*discontinuous/is)
  await fits(p)
  await follow(task, /retry/i)
  assert.equal(await note.inputValue(), 'Check each individual switch.')
})

test('one list survives a neighbourhood and normalisation keeps the support', async t => {
  const p = await open(t, '#weights')
  const task = p.getByRole('region', {name: /one list/i})
  await p.getByRole('radio', {name: /know open sets/i}).check()
  assert.match(await task.innerText(), /locally finite.*continuous.*positive.*subordinate/is)
  await show(task, /hint 1/i)
  assert.match(await task.innerText(), /list/i)
  assert.doesNotMatch(await task.innerText(), /divide/i)
  await show(task, /hint 2/i)
  assert.match(await task.innerText(), /divide/i)
  await show(task, /full solution/i)
  assert.match(await task.innerText(), /same list.*continuous.*positive.*quotient.*closure.*one/is)
  await fits(p)
})

for (const scripts of [true, false]) {
  test('work from either instrument without seeing a sample reading, scripts ' + scripts, async t => {
    const p = await open(t, '#line', scripts)
    const task = p.getByRole('region', {name: /instruments/i})
    assert.match(await task.innerText(), /x < 2.*x > −2.*8.*20.*continuous/is)
    assert.doesNotMatch(await task.innerText(), /14/)
    await show(task, /hint 1/i)
    assert.match(await task.innerText(), /closed/i)
    await show(task, /hint 2/i)
    assert.match(await task.innerText(), /divide/i)
    assert.doesNotMatch(await task.innerText(), /14/)
    await show(task, /full solution/i)
    assert.match(await task.innerText(), /support.*continuous.*8.*20.*14/is)
    await fits(p)
    await follow(task, /return to the switchboard/i)
    assert.match(p.url(), /#lamps$/)
  })
}

test('locate the extra input in the cover argument', async t => {
  const p = await open(t, '#cores')
  const task = p.getByRole('region', {name: /cover/i})
  assert.match(await task.innerText(), /paracompact.*locally finite.*closed.*normal.*partition/is)
  await show(task, /hint 1/i)
  assert.match(await task.innerText(), /closure/i)
  await show(task, /hint 2/i)
  assert.match(await task.innerText(), /zero/i)
  await show(task, /full solution/i)
  assert.match(await task.innerText(), /shrink.*separat.*choice.*locally finite.*normalise/is)
  await fits(p)
})

for (const scripts of [true, false]) {
  for (const [hash, heading, target, hidden] of [
    ['lamps', /switchboard/i, /continuous.*sum/is, /discontinuous/i],
    ['weights', /one list/i, /signed.*partition/is, /quotient/i],
    ['line', /instruments/i, /x ≤ −1.*x ≥ 1/is, /14/],
    ['cores', /cover/i, /Kⱼ.*partition/is, /multiple j/i]
  ]) {
    test('direct attempt at ' + hash + ' and back, scripts ' + scripts, async t => {
      const p = await open(t, '#' + hash, scripts)
      const task = p.getByRole('region', {name: heading})
      assert.ok(await task.evaluate(el => el.matches(':target')))
      assert.match(await task.innerText(), target)
      assert.doesNotMatch(await task.innerText(), hidden)
      const note = task.getByRole('textbox')
      await note.fill('Keep this alternative.')
      for (const hint of [/hint 2/i, /hint 1/i]) {
        await show(task, hint)
        assert.doesNotMatch(await task.innerText(), hidden)
      }
      await show(task, /full solution/i)
      assert.match(await task.innerText(), hidden)
      await fits(p)
      await follow(task, /retry/i)
      assert.equal(await note.inputValue(), 'Keep this alternative.')
      assert.ok(await note.evaluate(el => el === document.activeElement))
    })
  }
  test('visit the one-point extension from an unfinished attempt, scripts ' + scripts, async t => {
    const p = await open(t, '#lamps', scripts)
    const lamp = p.getByRole('region', {name: /switchboard/i})
    const note = lamp.getByRole('textbox')
    await note.fill('Hold this thought.')
    await show(lamp, /hint 1/i)
    const tab = p.waitForEvent('popup')
    await follow(lamp, /one-point extension/i)
    const other = await tab
    assert.match(other.url(), /infinity\.html#lamps$/)
    assert.equal(await other.evaluate(() => window.opener), null)
    assert.match(await other.getByRole('region', {name: /read the lamps/i}).innerText(), /discrete/i)
    await other.close()
    await follow(lamp, /retry/i)
    assert.equal(await note.inputValue(), 'Hold this thought.')
    assert.match(await lamp.innerText(), /singleton/i)
    assert.doesNotMatch(await lamp.innerText(), /half a unit|discontinuous/i)
  })
}

test('use the group comparison and both cover lemmas without losing a note', async t => {
  const p = await open(t, '#cores')
  const cover = p.getByRole('region', {name: /cover/i})
  const note = cover.getByRole('textbox')
  await note.fill('Leave room for the closure.')
  await show(cover, /full solution/i)
  for (const [label, target, goal] of [
    [/normal shrinking/i, /separation\.html#shrink$/, /protect a closed region/i],
    [/continuous separator/i, /dyadic\.html#dial$/, /two regions/i],
    [/fixed-point count/i, /orbit-counting\.html$/, /fixed points count orbits/i]
  ]) {
    const link = p.getByRole('link', {name: label})
    assert.equal(await link.getAttribute('target'), '_blank')
    assert.equal(await link.getAttribute('rel'), 'noopener')
    const [tab] = await Promise.all([p.waitForEvent('popup'), link.press('Enter')])
    await tab.waitForLoadState()
    assert.match(tab.url(), target)
    assert.match(await tab.getByRole('main').innerText(), goal)
    assert.equal(await tab.evaluate(() => window.opener), null)
    await tab.close()
    assert.equal(await note.inputValue(), 'Leave room for the closure.')
  }
  await follow(p, /resume the cover/i)
  assert.ok(await note.evaluate(el => el === document.activeElement))
})
