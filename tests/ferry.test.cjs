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
  await page.goto(pathToFileURL('library/study/ferry.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', {name}).press('Enter')
const field = (page, name) => page.getByRole('textbox', {name})
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('read every departure, change the sailing and revisit the initial list', async t => {
  const p = await open(t)
  const list = field(p, /my crossings/i)
  assert.match(await read(p), /Ash\s+dawn\s+Beech\s+noon\s+Cedar\s+noon/)
  assert.match(await read(p), /valid (exactly when|if and only if).*same time slot/s)
  await list.fill('All three?')
  assert.equal(await p.evaluate(() => window.find('(Beech, ★)')), false)
  await reveal(p, /^List hint 1/)
  await reveal(p, /^List hint 2/)
  assert.doesNotMatch(await read(p), /\(Beech, ★\)/)
  await reveal(p, /^Check my list/)
  assert.match(await read(p), /\(Beech, ★\).*\(Cedar, ★\).*Ash.*dusk.*empty/s)
  await fits(p)
  await follow(p, /edit my crossings/i)
  assert.equal(await list.inputValue(), 'All three?')
  assert.ok(await list.evaluate(el => document.activeElement === el))
})

for (const scripts of [true, false]) {
  test('book a whole family, visit the equaliser and resume at the empty case, scripts ' + scripts, async t => {
    const p = await open(t, '#tour', scripts)
    const tour = field(p, /my booking/i)
    await tour.fill('What happens to a tour of length zero?')
    await reveal(p, /^Tour hint 1/)
    assert.match(await read(p), /X × Y.*ordered pairs.*same.*both entries/s)
    await reveal(p, /^Tour hint 2/)
    const [tab] = await Promise.all([p.waitForEvent('popup'), follow(p, /visit the matching rows/i)])
    await tab.waitForLoadState()
    assert.match(tab.url(), /forks\.html#maps$/)
    await tab.close()
    assert.doesNotMatch(await read(p), /v\(t\) =/)
    await reveal(p, /^Book the tour/)
    assert.match(await read(p), /f\(x\) = g\(y\).*v\(t\) = \(a\(t\), b\(t\)\).*both coordinates.*empty.*image.*empty tour/s)
    assert.doesNotMatch(await read(p), /\(Beech, ★\)/)
    await fits(p)
    await follow(p, /resume my booking/i)
    assert.ok(await tour.evaluate(el => document.activeElement === el))
    assert.equal(await tour.inputValue(), 'What happens to a tour of length zero?')
  })
}

test('start directly with arrows and recover the third leg and both uniqueness steps', async t => {
  const page = await open(t, '#corner', false)
  await page.getByRole('radio', {name: /know products/}).check()
  const draft = field(page, /my square/i)
  await draft.fill('Can I cancel the last arrow?')
  assert.match(await read(page), /f ∘ a = g ∘ b.*p ∘ v = a.*q ∘ v = b/s)
  await reveal(page, /^Square hint 1/)
  await reveal(page, /^Square hint 2/)
  assert.doesNotMatch(await read(page), /e ∘ w = u/)
  await reveal(page, /^Build the square/)
  assert.ok(await page.getByRole('img', {name: /E.*Y.*X.*Z/}).isVisible())
  assert.match(await read(page), /f ∘ π₁.*g ∘ π₂.*π₁ ∘ e.*π₂ ∘ e.*e ∘ v = u.*diagonal.*e ∘ w = u.*monic/s)
  await fits(page)
  await follow(page, /resume my square/i)
  assert.ok(await draft.evaluate(el => document.activeElement === el))
  assert.equal(await draft.inputValue(), 'Can I cancel the last arrow?')
})

test('transfer to groups, revisit the timetable and keep the group attempt', async t => {
  const page = await open(t, '#groups')
  const notes = field(page, /my subgroup/i)
  await notes.fill('Does a new sailing give an empty group?')
  await reveal(page, /^Group hint 1/)
  await reveal(page, /^Group hint 2/)
  assert.doesNotMatch(await read(page), /kernel of f/)
  await reveal(page, /^Check the group/)
  assert.match(await read(page), /\(1, 1\).*f\(xx′\).*f\(x⁻¹\).*a\(t\).*kernel of f.*identity/s)
  await fits(page)
  await follow(page, /back to the timetable/i)
  assert.ok(await field(page, /my crossings/i).evaluate(el => document.activeElement === el))
  assert.equal(await notes.inputValue(), 'Does a new sailing give an empty group?')
})

test('inspect the changed sailing and a proof through their public files', async t => {
  const page = await open(t)
  const list = field(page, /my crossings/i)
  await list.fill('Why does dawn matter?')
  assert.equal(await page.evaluate(() => window.find('Arche.Ferry')), false)
  await reveal(page, /^Sources and evidence/)
  for (const [name, pattern] of [
    ['Noon collision', /Arche\.Ferry\.lostTrain/],
    ['Changed sailing', /Arche\.Ferry\.backAtDusk/],
    ['Smith 98', /Theorem 98/],
    ['Proof steps', /Arche\.Ferry\.everyCorner/],
    ['Lean source', /theorem kernelSquare/],
    ['Public import', /#print axioms Arche.Ferry.groupAnswer/],
    ['Proof guide', /M021\/S.p206-209/]
  ]) {
    const arrival = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(download => ({ download }))
    ])
    await page.getByRole('link', {name, exact: true}).press('Enter')
    const {tab, download} = await arrival
    if (tab) {
      assert.equal(await tab.evaluate(() => window.opener === null), true)
      assert.match(await tab.locator('body').innerText(), pattern)
      await tab.close()
    } else {
      let content = ''
      for await (const chunk of await download.createReadStream()) content += chunk
      assert.match(content, pattern)
    }
  }
  await fits(page)
  await follow(page, /back to the timetable/i)
  assert.equal(await list.inputValue(), 'Why does dawn matter?')
  assert.doesNotMatch(await read(page), /\(Beech, ★\)/)
})

test('resume the group attempt from the product lesson and test tomorrow independently', async t => {
  const page = await open(t, '#groups', false)
  const group = field(page, /my subgroup/i)
  await group.fill('Maybe the second projection is enough')
  const [tab] = await Promise.all([page.waitForEvent('popup'), follow(page, /group product test/i)])
  await tab.waitForLoadState()
  assert.match(tab.url(), /one-probe\.html$/)
  await tab.close()
  assert.match(await group.inputValue(), /second projection/)
  const ret = field(page, /my prediction for dusk/i)
  await ret.fill('No tickets, no obligations?')
  await reveal(page, /^Return hint 1/)
  await reveal(page, /^Return hint 2/)
  assert.doesNotMatch(await read(page), /such an order has no stages/i)
  await reveal(page, /^Check the booking promise/)
  assert.match(await read(page), /no stages.*unique/s)
  assert.doesNotMatch(await read(page), /must preserve the identity/)
  await reveal(page, /^Comparison hint/)
  await reveal(page, /^Compare with groups/)
  assert.match(await read(page), /must preserve the identity.*dusk/s)
  assert.equal(await ret.inputValue(), 'No tickets, no obligations?')
  await fits(page)
  await follow(page, /back to the timetable/i)
  assert.ok(await field(page, /my crossings/i).evaluate(el => document.activeElement === el))
})
