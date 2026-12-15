const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function openQuestion(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 750 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/round-trips.html').href)
  return page
}

const read = page => page.getByRole('main').innerText()
const narrow = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)

test('trace an integer and try starting at the other end without revealing the answer', async t => {
  const page = await openQuestion(t)
  const attempt = page.getByRole('textbox', { name: /prediction/i })
  await attempt.fill('Do we get every pair back?')
  assert.match(await read(page), /g\(x, y\) = y − x/)
  await page.getByRole('img', { name: /integer.*pair.*integer/i }).waitFor()
  assert.equal(await page.evaluate(() => window.find('(3, 6)')), false)
  await page.getByText(/trace 4/i).press('Enter')
  assert.match(await read(page), /\(4, 8\)/)
  assert.equal(await page.evaluate(() => window.find('(3, 6)')), false)
  await page.getByText(/check both starts/i).press('Enter')
  assert.match(await read(page), /\(3, 6\)/)
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.equal(await attempt.evaluate(field => field === document.activeElement), true)
  assert.equal(await attempt.inputValue(), 'Do we get every pair back?')
  assert.ok(await narrow(page))
})

test('both entries keep the arrow laws and let me find the inverse proof one step at a time', async t => {
  const page = await openQuestion(t)
  assert.match(await read(page), /coordinate|entry by entry/i)
  await page.getByRole('radio', { name: /know homomorphisms/i }).press('Space')
  assert.doesNotMatch(await read(page), /entry by entry/i)
  await page.getByText(/check the arrow laws/i).press('Enter')
  assert.match(await read(page), /h\(g\(f\(a\)\)\)/)
  assert.match(await read(page), /id.*∘ f/)
  const argument = page.getByRole('textbox', { name: /proof/i })
  await argument.fill('I know the two maps undo one another as functions.')
  await page.getByText(/first hint.*inverse/i).press('Enter')
  assert.equal(await page.evaluate(() => window.find('r(f(r(x))')), false)
  await page.getByText(/second hint.*inverse/i).press('Enter')
  assert.equal(await page.evaluate(() => window.find('r(x · y) = r(')), false)
  await page.getByText(/compare both directions/i).press('Enter')
  const proof = await read(page)
  assert.match(proof, /r\(x · y\) = r\(/)
  assert.match(proof, /injective/)
  assert.match(proof, /surjective/)
  await page.getByRole('link', { name: /return.*proof/i }).press('Enter')
  assert.equal(await argument.evaluate(field => field === document.activeElement), true)
  assert.ok(await narrow(page))
})

for (const javaScript of [true, false]) {
  test('a visit to inverse images preserves the attempt and keeps the repair hidden, scripts ' + javaScript, async t => {
    const page = await openQuestion(t, javaScript)
    const attempt = page.getByRole('textbox', { name: /space/i })
    await attempt.fill('What if I single out 0?')
    const tab = page.waitForEvent('popup')
    await page.getByRole('link', { name: /inverse images/i }).press('Enter')
    const detour = await tab
    await detour.getByRole('heading', { name: /follow.*backwards/i }).waitFor()
    await detour.close()
    await page.getByRole('link', { name: /resume.*space/i }).press('Enter')
    assert.equal(await attempt.inputValue(), 'What if I single out 0?')
    assert.equal(await attempt.evaluate(field => field === document.activeElement), true)
    await page.getByText(/hint 1.*space/i).press('Enter')
    assert.doesNotMatch(await read(page), /not open in I/)
    await page.getByText(/hint 2.*space/i).press('Enter')
    await page.getByText(/compare the spaces/i).press('Enter')
    assert.match(await read(page), /not open in I/)
    assert.doesNotMatch(await read(page), /\(x, x \+ d\)/)
    await page.getByText(/check the new slip/i).press('Enter')
    assert.match(await read(page), /\(x, x \+ d\)/)
    assert.ok(await narrow(page))
    await page.getByRole('link', { name: /back.*first prediction/i }).press('Enter')
    assert.equal(await page.getByRole('textbox', { name: /prediction/i })
      .evaluate(field => field === document.activeElement), true)
  })
}

test('evidence distinguishes the group proof from the changed category and the new task', async t => {
  const page = await openQuestion(t)
  const { readFile } = require('node:fs/promises')
  await page.getByText(/sources and evidence/i).press('Enter')
  for (const [label, expected] of [
    [/Smith.*source map/i, 'S.p033-036.inverse'],
    [/group proof/i, 'Arche.RoundTrips.reversible'],
    [/two-point witness/i, 'Arche.RoundTrips.spaces'],
    [/slip solution/i, 'Arche.RoundTrips.repair'],
    [/Lean source/i, 'theorem inverseRule'],
    [/replay guide/i, 'round_trips.lean'],
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.ok(await narrow(page))
})
