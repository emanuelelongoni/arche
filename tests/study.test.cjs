// Run from the repository root. See library/study/README.md.
const assert = require('node:assert/strict')
const { test } = require('node:test')
const { readFile } = require('node:fs/promises')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

const entry = pathToFileURL('library/study/orbit-stabiliser.html')

async function openQuestion(t, width = 1000) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ viewport: { width, height: 800 } })
  const page = await context.newPage()
  page.setDefaultTimeout(3000)
  const errors = []
  page.on('pageerror', error => errors.push(error))
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  t.after(() => assert.deepEqual(errors, []))
  await page.goto(entry.href)
  return page
}

test('a reader can choose the short route and try the question privately', async t => {
  const page = await openQuestion(t)
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /draft/i)
  assert.match(await read(), /unassessed/i)
  await page.getByRole('radio', { name: /know.*cosets/i }).press('Space')
  assert.match(await read(), /gH/)
  assert.doesNotMatch(await read(), /absorb|injective|surjective|bijection/i)
  const attempt = page.getByRole('textbox', { name: /attempt/i })
  await attempt.fill('Try undoing h.')
  assert.equal(await attempt.inputValue(), 'Try undoing h.')
})

test('without the equality criterion a keyboard reader can learn it and come back', async t => {
  const page = await openQuestion(t, 320)
  const press = key => page.keyboard.press(key)
  const noOverflow = async () => assert.equal(
    await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await press('Tab')
  await press('ArrowRight')
  assert.equal(await page.getByRole('link', { name: /coset/i }).count(), 0)
  await press('ArrowLeft')
  assert.match(await page.getByRole('main').innerText(), /two names/i)
  await noOverflow()
  await page.getByRole('textbox').fill('Can I cancel h?')
  await press('Tab')
  await press('Enter')
  assert.match(page.url(), /#cosets$/)
  assert.match(await page.getByRole('main').innerText(), /absorb/i)
  assert.doesNotMatch(await page.getByRole('main').innerText(), /injective|surjective/i)
  await noOverflow()
  await press('Tab')
  await press('Enter')
  assert.match(page.url(), /#question$/)
  await press('Tab')
  assert.equal(await page.getByRole('textbox').inputValue(), 'Can I cancel h?')
  assert.equal(await page.getByRole('textbox').evaluate(field => field === document.activeElement), true)
})

test('hints, named solution and its evidence require separate deliberate reveals', async t => {
  const page = await openQuestion(t, 320)
  const read = () => page.getByRole('main').innerText()
  const reveal = async name => {
    await page.getByText(name).press('Enter')
  }
  assert.equal(await page.evaluate(() => window.find('injective')), false)
  await reveal(/first hint/i)
  await page.getByText(/undo/i).first().waitFor()
  assert.doesNotMatch(await read(), /injective|surjective|bijection|transporter/i)
  await reveal(/second hint/i)
  await page.getByText(/reverse/i).first().waitFor()
  assert.doesNotMatch(await read(), /injective|surjective|bijection|transporter/i)
  await reveal(/show solution/i)
  await page.getByRole('heading', { name: /transporter/i }).waitFor()
  await page.getByRole('heading', { name: /bijection/i }).waitFor()
  assert.match(await read(), /well defined/i)
  assert.match(await read(), /injective/i)
  assert.match(await read(), /surjective/i)
  assert.doesNotMatch(await read(), /grp\.actions/)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

// Chromium may display a local source file or start a download, depending on MIME type.
async function openSource(page, url) {
  const view = await page.context().newPage()
  const text = await Promise.any([
    view.waitForEvent('download', { timeout: 3000 }).then(async file => readFile(await file.path(), 'utf8')),
    view.goto(url).then(() => view.locator('body').innerText())
  ])
  await view.close()
  return text
}

test('both routes lead to the draft proof, a step map and actual sources', async t => {
  const page = await openQuestion(t)
  for (const route of [/walk.*cosets/i, /know.*cosets/i]) {
    const read = () => page.getByRole('main').innerText()
    await page.getByRole('radio', { name: route }).check()
    await page.getByText(/show solution/i).press('Enter')
    await page.getByText(/sources and evidence/i).press('Enter')
    await page.getByText('grp.actions.orbit-stabiliser.proof-coset-bijection', { exact: true }).waitFor()
    assert.match(await read(), /transporter/)
    assert.match(await read(), /orbitPairing/)
    assert.match(await read(), /independent review/i)
    assert.match(await read(), /owner acceptance/i)
    const sources = await page.getByRole('link').evaluateAll(
      links => links.filter(link => !link.hash).map(link => link.href))
    assert.ok(sources.some(link => link.endsWith('/OrbitStabiliser.lean')))
    assert.ok(sources.some(link => link.endsWith('/grp.actions.orbit-stabiliser.proof-coset-bijection.yaml')))
    for (const link of sources) {
      const record = await openSource(page, link)
      assert.ok(record.length > 0)
      if (link.endsWith('/grp.actions.orbit-stabiliser.proof-coset-bijection.yaml')) {
        assert.match(record, /^status: draft$/m)
        assert.match(record, /^proves: grp\.actions\.orbit-stabiliser-bijection$/m)
        assert.match(record, /Arche\.Lessons\.Actions\.OrbitStabiliser\.orbitPairing/)
      }
    }
    await page.reload()
    assert.doesNotMatch(await read(), /orbitPairing|injective|surjective/i)
  }
})

test('closing a worked answer immediately hides it from Find across study routes', async t => {
  const page = await openQuestion(t)
  for (const [route, button, term] of [
    ['orbit-stabiliser', /show solution/i, 'injective'],
    ['pair-codes', /check the wiring/i, 'North and East both give'],
    ['finite-towers', /worked solution/i, 'cofinality for divisibility'],
    ['two-point-action', /worked solution/i, 'permutation'],
    ['unique-left-identity', /independent solution/i, 'd = b − be'],
  ]) {
    await page.goto(new URL(route + '.html', entry).href)
    const toggle = page.getByText(button)
    await toggle.press('Enter')
    await page.getByText(term).first().waitFor()
    await toggle.press('Enter')
    assert.equal(await page.evaluate(text => window.find(text), term), false, route)
  }
})
