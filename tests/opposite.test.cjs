const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, javaScriptEnabled = true, fragment = '') {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/opposite.html').href + fragment)
  return page
}

const read = page => page.getByRole('main').innerText()
const narrow = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)
const reveal = (page, label) => page.getByText(label).press('Enter')

test('compute the two paths before seeing a common value and test a change of sign', async t => {
  const page = await open(t)
  const prediction = page.getByRole('textbox', { name: /prediction/i })
  await prediction.fill('Is the order of subtraction important?')
  assert.match(await read(page), /first follow/)
  await page.getByRole('radio', { name: /know composition/i }).press('Space')
  assert.doesNotMatch(await read(page), /first follow/)
  assert.match(await read(page), /r.*P → N/)
  await page.getByRole('img', { name: /From P across by r.*n.*s.*r/ }).waitFor()
  await reveal(page, /^First hint.*slip/)
  assert.doesNotMatch(await read(page), /−3/)
  await reveal(page, /^Second hint.*slip/)
  assert.equal(await page.evaluate(() => window.find('−3')), false)
  await reveal(page, /^Compare the two readings/)
  assert.match(await read(page), /−3/)
  assert.match(await read(page), /−\(y − x\) = x − y/)
  assert.match(await read(page), /3 ≠ −3/)
  await page.getByRole('link', { name: /revisit.*prediction/i }).press('Enter')
  assert.ok(await focused(prediction))
  assert.ok(await narrow(page))
})

for (const scripts of [true, false]) {
  test('repair a typed path without asking the reader for an inverse, scripts ' + scripts, async t => {
    const page = await open(t, scripts)
    const repair = page.getByRole('textbox', { name: /my repair/i })
    await repair.fill('Put the ends back')
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: /visit.*slips/i }).press('Enter')
    const guest = await popup
    await guest.getByRole('heading', { name: /run it backwards/i }).waitFor()
    await guest.close()
    await page.getByRole('link', { name: /resume.*repair/i }).press('Enter')
    assert.ok(await focused(repair))
    assert.match(await read(page), /n★ ∘ r★/)
    await reveal(page, /^Second hint.*reversal/)
    assert.doesNotMatch(await read(page), /r★ ∘ n★/)
    await reveal(page, /^Check my reversal/)
    await page.getByRole('img', { name: /bottom right.*n star.*r star/i }).waitFor()
    assert.match(await read(page), /r★ ∘ n★ = s★ ∘ r★/)
    assert.match(await read(page), /\(3, 6\)/)
    assert.equal(await repair.inputValue(), 'Put the ends back')
    assert.ok(await narrow(page))
  })
}

test('pin either corner of the original square and follow the reversed triangles', async t => {
  const page = await open(t)
  const triangles = page.getByRole('textbox', { name: /my triangles/i })
  await triangles.fill('Does r play the same part in both?')
  await page.getByRole('img', { name: /diagonal.*top left.*bottom right/i }).waitFor()
  assert.match(await read(page), /g ∘ j = f/)
  assert.match(await read(page), /j ∘ f = g/)
  await reveal(page, /^First hint.*corner/)
  await reveal(page, /^Second hint.*corner/)
  assert.equal(await page.evaluate(() => window.find('n★ → d★')), false)
  await reveal(page, /^Read the triangles/)
  for (const arrow of ['r : d → n', 's : d → r', 'n : r → d', 'r : s → d',
    'r★ : n★ → d★', 's★ : r★ → d★']) {
    assert.ok((await read(page)).includes(arrow), arrow)
  }
  await page.getByRole('link', { name: /back.*triangles/i }).press('Enter')
  assert.ok(await focused(triangles))
  assert.ok(await narrow(page))
})

test('dualise the quantifiers and test the tempting converse on slips without scripts', async t => {
  const page = await open(t, false, '#dual')
  const claim = page.getByRole('textbox', { name: /my universal/i })
  await claim.fill('Only one adapter?')
  await reveal(page, /^First hint.*identity/)
  await reveal(page, /^Second hint.*identity/)
  assert.doesNotMatch(await read(page), /initial object/)
  await reveal(page, /^Check existence/)
  assert.match(await read(page), /initial object/)
  assert.match(await read(page), /j ∘ id.*? = f/)
  const last = page.getByRole('textbox', { name: /return.*reader/i })
  await last.fill('Choose the first entry freely')
  assert.doesNotMatch(await read(page), /\(1, t \+ 1\)/)
  await reveal(page, /^First hint.*return/)
  await reveal(page, /^Second hint.*return/)
  await reveal(page, /^Try the two adapters/)
  assert.match(await read(page), /\(1, t \+ 1\)/)
  await page.getByRole('link', { name: /return.*universal/i }).press('Enter')
  assert.ok(await focused(claim))
  assert.equal(await last.inputValue(), 'Choose the first entry freely')
  assert.ok(await narrow(page))
})

test('follow the original slip problem to the new square and public proof steps offline', async t => {
  const { readFile } = require('node:fs/promises')
  const slips = await open(t, false)
  await slips.goto(pathToFileURL('library/study/round-trips.html').href)
  const popup = slips.waitForEvent('popup')
  await slips.getByRole('link', { name: /temperature/i }).press('Enter')
  const page = await popup
  page.setDefaultTimeout(2500)
  await page.getByRole('heading', { name: /temperature change/i }).waitFor()
  await reveal(page, /^Sources and evidence/)
  for (const [label, expected] of [
    [/Smith.*map/i, 'S.p079-082.slice'],
    [/order.*proof/i, 'Arche.SlipSquare.reversed'],
    [/six triangles/i, 'Arche.SlipSquare.triangles'],
    [/writer witness/i, 'Arche.SlipSquare.writers'],
    [/Lean source/i, 'theorem initialIdentity'],
    [/replay guide/i, 'tests/opposite.lean'],
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.ok(await narrow(page))
})
