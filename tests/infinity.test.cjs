const { test } = require('node:test')
const assert = require('node:assert/strict')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, entry, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 720 } })
  page.setDefaultTimeout(4000)
  page.context().on('request', r => assert.equal(new URL(r.url()).protocol, 'file:'))
  await page.goto(pathToFileURL('library/study/infinity.html').href + entry)
  return page
}

const follow = (area, name) => area.getByRole('link', {name}).press('Enter')
const show = (area, label) => area.getByText(label).press('Enter')
const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('make a proposal before seeing the correction to the printed criterion', async t => {
  const p = await open(t, '')
  await follow(p.getByRole('navigation'), /one extra point/i)
  const task = p.getByRole('region', {name: /one extra point/i})
  assert.match(await task.innerText(), /dense.*compact Hausdorff.*locally compact.*neighbourhood.*unique/is)
  assert.equal(await p.evaluate(() => window.find('noncompact')), false)
  const note = task.getByRole('textbox')
  await note.fill('Test with a small discrete space')
  await show(task, /hint 1/i)
  assert.match(await task.innerText(), /miss/i)
  assert.doesNotMatch(await task.innerText(), /noncompact|isolated/i)
  await show(task, /hint 2/i)
  assert.match(await task.innerText(), /compact.*cover/is)
  await show(task, /full solution/i)
  assert.match(await task.innerText(), /singleton.*noncompact.*union.*subcover.*disjoint.*dense.*unique/is)
  await fits(p)
  await follow(task, /retry/i)
  assert.equal(await note.inputValue(), 'Test with a small discrete space')
})

for (const [hash, heading, prompt, answer] of [
  ['build', /one extra point/i, /embedding.*Hausdorff.*compact.*unique/is,
    /p.*closed.*singleton.*noncompact.*union.*subcover.*dense.*bijection/is],
  ['travel', /sequence/i, /X.*∞.*compact.*converge.*X/is,
    /trace.*compact.*eventually.*neighbourhood.*tail/is],
  ['lamps', /lamp/i, /discrete.*compact.*0, 1, 2.*0, 1, 0, 3.*limit/is,
    /singleton.*finite.*tail.*bound.*even.*odd/is]
]) {
  for (const scripts of [true, false]) {
    test('enter ' + hash + ' on its own with scripts ' + scripts, async t => {
      const p = await open(t, '#' + hash, scripts)
      await p.getByRole('radio', {name: /know open/i}).check()
      const task = p.getByRole('region', {name: heading})
      assert.match(await task.innerText(), prompt)
      const note = task.getByRole('textbox')
      await note.fill('Keep this alternative.')
      await show(task, /hint 2/i)
      assert.doesNotMatch(await task.innerText(), answer)
      await show(task, /hint 1/i)
      assert.doesNotMatch(await task.innerText(), answer)
      await show(task, /full solution/i)
      assert.match(await task.innerText(), answer)
      await fits(p)
      await follow(task, /retry/i)
      assert.equal(await note.evaluate(f => f === document.activeElement), true)
      assert.equal(await note.inputValue(), 'Keep this alternative.')
    })
  }
}

for (const scripts of [true, false]) {
  test('visit the panel and inspect evidence without losing a prediction, scripts ' + scripts, async t => {
    const p = await open(t, '#lamps', scripts)
    const task = p.getByRole('region', {name: /lamp/i})
    const note = task.getByRole('textbox')
    await note.fill('I will watch lamp zero.')
    await show(task, /hint 1/i)
    const visit = async (label, address, text) => {
      const [tab] = await Promise.all([p.waitForEvent('popup'), follow(p, label)])
      await tab.waitForLoadState()
      assert.match(tab.url(), address)
      assert.equal(await tab.evaluate(() => window.opener), null)
      assert.match(await tab.locator('body').innerText(), text)
      await tab.close()
      assert.equal(await note.inputValue(), 'I will watch lamp zero.')
      assert.match(await task.innerText(), /hardest to stay/i)
    }
    await show(p, /^Sources and evidence/)
    await visit(/proof guide/i, /infinity\.md$/, /M072\.q08/)
    assert.doesNotMatch(await task.innerText(), /initial segment/i)
    await show(task, /full solution/i)
    await visit(/switchboard/i, /windows\.html#switch$/, /hub/i)
    await follow(task, /return to the sequence/i)
    assert.match(p.url(), /#journey$/)
    await follow(p, /resume the lamps/i)
    assert.equal(await note.evaluate(f => f === document.activeElement), true)
    assert.equal(await note.inputValue(), 'I will watch lamp zero.')
    await fits(p)
  })
}
