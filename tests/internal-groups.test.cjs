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
  await page.goto(pathToFileURL('library/study/internal-groups.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', {name}).press('Enter')
const field = (page, name) => page.getByRole('textbox', {name})
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('try both ways of feeding three numbers into one operation', async t => {
  const page = await open(t)
  const argument = field(page, /my two paths/i)
  assert.match(await read(page), /6, 4, 1.*G × G.*G → 1/s)
  await argument.fill('Is moving the brackets a group law?')
  assert.equal(await page.evaluate(() => window.find('6 − 3')), false)
  await reveal(page, /^Paths hint 1/)
  await reveal(page, /^Paths hint 2/)
  assert.doesNotMatch(await read(page), /6 − 3/)
  await reveal(page, /^Trace both paths/)
  assert.match(await read(page), /2 − 1 = 1.*6 − 3 = 3.*α.*1 → G.*e ∘ !/s)
  assert.match(await read(page), /m\(\(x, y\)\).*m\(\(y, z\)\)/s)
  await fits(page)
  await follow(page, /revisit my two paths/i)
  assert.equal(await argument.inputValue(), 'Is moving the brackets a group law?')
  assert.ok(await argument.evaluate(node => document.activeElement === node))
})

for (const scripted of [true, false]) {
  test('carry the projection test into the unit question and back, scripts ' + scripted, async t => {
    const page = await open(t, '#unit', scripted)
    await page.getByRole('radio', {name: /know pairing/}).check()
    assert.doesNotMatch(await read(page), /Inserting a matching identity/)
    const attempt = field(page, /my unit/i)
    await attempt.fill('Try one input of my choosing.')
    await reveal(page, /^Unit hint 1/)
    const [readings] = await Promise.all([
      page.waitForEvent('popup'), follow(page, /two readings test/i)
    ])
    await readings.waitForLoadState()
    assert.match(readings.url(), /pair-codes.html#argument$/)
    assert.match(await read(readings), /p₁ ∘ u = p₁ ∘ v/)
    await readings.close()
    await reveal(page, /^Unit hint 2/)
    assert.doesNotMatch(await read(page), /e = m ∘ ⟨e, f⟩/)
    await reveal(page, /^Compare the two units/)
    assert.match(await read(page), /! ∘ x.*⟨a ∘ x, b ∘ x⟩.*e = m ∘ ⟨e, f⟩ = f/s)
    await fits(page)
    await follow(page, /resume my unit/i)
    assert.equal(await attempt.inputValue(), 'Try one input of my choosing.')
  })

  test('check the same functions in Top and revisit a prediction, scripts ' + scripted, async t => {
    const page = await open(t, '#top', scripted)
    const attempt = field(page, /my continuity/i)
    await attempt.fill('Is the point automatic?')
    await reveal(page, /^Topology hint 1/)
    const [opens] = await Promise.all([
      page.waitForEvent('popup'), follow(page, /inverse images/i)
    ])
    await opens.waitForLoadState()
    assert.match(opens.url(), /topology.html#open-sets$/)
    assert.match(await read(opens), /open set V/)
    await opens.close()
    await reveal(page, /^Topology hint 2/)
    assert.doesNotMatch(await read(page), /jointly continuous/)
    await reveal(page, /^Check continuity/)
    assert.match(await read(page), /jointly continuous.*inversion.*constant.*product topology.*five/s)
    await fits(page)
    await follow(page, /resume my continuity/i)
    assert.equal(await attempt.inputValue(), 'Is the point automatic?')
    await follow(page, /back to my envelopes/i)
    assert.ok(await field(page, /my two paths/i).evaluate(el => el === document.activeElement))
  })
}

test('inspect the calculation and proofs without losing any of the three attempts', async t => {
  const page = await open(t)
  const attempts = [/my two paths/i, /my unit/i, /my continuity/i]
  for (const [j, name] of attempts.entries()) await field(page, name).fill('Idea ' + j)
  await reveal(page, /^Topology hint 1/)
  assert.equal(await page.evaluate(() => window.find('Arche.InternalGroups')), false)
  await reveal(page, /^Sources and evidence/)
  for (const [name, pattern] of [
    ['Subtraction', /Arche\.InternalGroups\.failure/],
    ['Regrouping', /Products\.roundTrips/],
    ['Set proof', /Arche\.InternalGroups\.inSets/],
    ['Unit proof', /Products\.unitUnique/],
    ['Top proof', /Arche\.InternalGroups\.inTop/],
    ['Return proof', /Arche\.InternalGroups\.noTopology/],
    ['Smith locators', /Definition 61/],
    ['Lean source', /theorem forgetDiagrams/],
    ['Public import', /#check_failure/],
    ['Proof guide', /M018\/S.p143-146/]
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
      let body = ''
      for await (const chunk of await download.createReadStream()) body += chunk
      assert.match(body, pattern)
    }
  }
  await fits(page)
  for (const [j, name] of attempts.entries()) assert.equal(await field(page, name).inputValue(), 'Idea ' + j)
  assert.match(await read(page), /Locate the product/)
  assert.doesNotMatch(await read(page), /jointly continuous/)
  await follow(page, /resume the topology/i)
  assert.ok(await field(page, /my continuity/i).evaluate(el => el === document.activeElement))
})
