const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 680 } })
  context.setDefaultTimeout(2500)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/root-choices.html').href + anchor)
  return page
}
const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const note = (page, name) => page.getByRole('textbox', { name })
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripted of [true, false]) {
  test('try three targets and follow the extension through a product, scripts ' + scripted, async t => {
    const page = await open(t, '', scripted)
    assert.match(await read(page), /∛2.*ℚ.*ℝ.*ℂ.*normal/s)
    const work = note(page, /three counts/i)
    await work.fill('The degree is three. Why would the target matter?')
    await reveal(page, /^First hint/)
    await reveal(page, /^Second hint/)
    assert.doesNotMatch(await read(page), /0, 1, 3|0, 1 and 3/)
    await reveal(page, /^Build the map and/)
    assert.match(await read(page), /σ.*minimal polynomial.*remainder.*product.*injective.*distinct/s)
    await reveal(page, /^Check the three/)
    assert.match(await read(page), /0, 1, 3.*separable.*split.*normal/s)
    await fits(page)
    await follow(page, /resume my count/i)
    assert.match(await work.inputValue(), /degree/i)
  })
}

for (const scripted of [true, false]) {
  test('change characteristic, compare with the swap and return to the same prediction, scripts ' + scripted, async t => {
    const page = await open(t, '#square', scripted)
    await page.getByRole('radio', { name: /know power/i }).check()
    assert.doesNotMatch(await read(page), /unique coefficients|0, 1, 3|purely inseparable/)
    const work = note(page, /square/i)
    await work.fill('Two copies in the closure?')
    await reveal(page, /^Square hint 1/)
    await reveal(page, /^Square hint 2/)
    assert.doesNotMatch(await read(page), /purely inseparable|0, 1, 3/)
    await reveal(page, /^Check the square/)
    assert.match(await read(page), /even.*irreducible.*\(X − b\)².*one embedding.*purely inseparable.*normal/is)
    await fits(page)
    const [next] = await Promise.all([page.waitForEvent('popup'), follow(page, /coordinate swap/i)])
    await next.waitForLoadState()
    assert.match(next.url(), /swap-field\.html#question$/)
    assert.match(await read(next), /squaring/i)
    await next.close()
    await follow(page, /resume my square/i)
    assert.equal(await work.inputValue(), 'Two copies in the closure?')
    await follow(page, /back to the cube/i)
    assert.match(page.url(), /#cube$/)
    assert.doesNotMatch(await read(page), /0, 1, 3/)
  })
}

test('take a ring detour and inspect both declarations without opening the test cases', async t => {
  const page = await open(t, '#maps')
  await page.setViewportSize({ width: 1024, height: 768 })
  const work = note(page, /test for b/i)
  await work.fill('Which relation matters?')
  const [next] = await Promise.all([page.waitForEvent('popup'), follow(page, /ring quotient/i)])
  await next.waitForLoadState()
  assert.match(next.url(), /forced-maps\.html#classes$/)
  assert.match(await read(next), /ideal/i)
  await next.close()
  await follow(page, /resume my test/i)
  assert.equal(await work.inputValue(), 'Which relation matters?')
  assert.equal(await page.evaluate(() => window.find('0, 1, 3')), false)
  await reveal(page, /^Sources and evidence/)
  for (const [name, pattern] of [
    ['Substitution', /Arche\.RootChoices\.extendUniquely/],
    ['Multiplication', /Arche\.RootChoices\.product/],
    ['Count', /Arche\.RootChoices\.count/],
    ['Split test', /Arche\.RootChoices\.splitCount/],
    ['Closed target', /Arche\.RootChoices\.closedCount/],
    ['Cube solution', /Arche\.RootChoices\.threeTargets/],
    ['Square solution', /Arche\.RootChoices\.squareCase/],
    ['Witness', /Arche\.RootChoices\.repeated/],
    ['Comparison', /Arche\.RootChoices\.diagnose/],
    ['Source map', /Theorem 2\.11/],
    ['Proof guide', /M043\/F.p065-068/],
    ['Lean source', /theorem extendOnce/],
    ['Import test', /#print axioms Arche.RootChoices.repeated/]
  ]) {
    const arrival = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(download => ({ download }))
    ])
    await page.getByRole('link', {name, exact: true}).press('Enter')
    const { tab, download } = await arrival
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
  assert.equal(await work.inputValue(), 'Which relation matters?')
  assert.doesNotMatch(await read(page), /0, 1, 3/)
  await fits(page)
})

test('compare the two diagnoses without opening either worked example', async t => {
  const page = await open(t, '#return', false)
  const work = note(page, /diagnosis/i)
  await work.fill('Check which polynomial already splits.')
  await reveal(page, /^Diagnosis hint/)
  assert.doesNotMatch(await read(page), /0, 1, 3|purely inseparable|count stays one/i)
  await reveal(page, /^Compare my diagnoses/)
  assert.match(await read(page), /ℝ to ℂ.*one.*three.*Ω.*one.*splits.*separable/is)
  await reveal(page, /^Compare my diagnoses/)
  assert.equal(await work.inputValue(), 'Check which polynomial already splits.')
  await fits(page)
})

for (const scripted of [true, false]) {
  for (const route of [/explain the coordinates/i, /know power bases/i]) {
    test(`look up separability at the square with ${route}, scripts ${scripted}`, async t => {
      const page = await open(t, '#square', scripted)
      await page.getByRole('radio', { name: route }).check()
      const work = note(page, /square/i)
      await work.fill('What must I test?')
      const task = page.getByRole('region', { name: /no roots can be missing/i })
      await task.getByText(/^Terms for/).press('Enter')
      assert.match(await task.innerText(), /separable.*each root.*once/is)
      assert.match(await task.innerText(), /normal.*irreducible.*splits/is)
      assert.doesNotMatch(await read(page), /0, 1, 3|purely inseparable|one embedding|\(X − b\)²|distinct count is d/i)
      await fits(page)
      await task.getByText(/^Terms for/).press('Enter')
      assert.equal(await work.inputValue(), 'What must I test?')
    })
  }
}
