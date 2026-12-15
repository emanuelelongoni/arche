const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, entry = 'library/study/conjugators.html') {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL(entry).href)
  return page
}

test('return from the repaired hypothesis to the original question, note and help', async t => {
  const page = await open(t)
  const read = () => page.getByRole('main').innerText()
  const draft = page.getByRole('textbox', { name: /attempt/i })
  const note = 'I have a bijection but what about odd steps?'
  await page.getByRole('link', { name: /one conjugator/i }).press('Enter')
  assert.match(await read(), /one.*g.*G/)
  assert.equal(await page.evaluate(() => window.find('even integers')), false)
  await draft.fill(note)
  await page.getByText(/first hint/i).press('Enter')
  await page.getByRole('button', { name: /save attempt/i }).press('Enter')
  await page.getByText(/revision 1 saved/i).waitFor()
  await page.getByText(/show solution/i).press('Enter')
  await page.getByText(/even integers/i).waitFor()
  await page.getByRole('link', { name: /every conjugator/i }).press('Enter')
  assert.match(await read(), /every x ∈ G/)
  await page.getByRole('button', { name: /resume saved/i }).press('Enter')
  assert.equal(await draft.inputValue(), '')
  await draft.fill('Can I test the inverse?')
  await page.getByRole('button', { name: /save attempt/i }).press('Enter')
  await page.getByText(/show solution/i).press('Enter')
  await page.getByText(/x = g⁻¹/).waitFor()
  await page.getByText(/evidence/i).press('Enter')
  assert.match(await read(), /exercise04BothContainments/)
  await page.getByRole('link', { name: /return.*attempt/i }).press('Enter')
  assert.equal(await draft.evaluate(box => box === document.activeElement), true)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await page.getByRole('link', { name: /one conjugator/i }).press('Enter')
  await page.getByRole('button', { name: /resume saved/i }).press('Enter')
  assert.equal(await draft.inputValue(), note)
  assert.match(await read(), /help opened.*first hint/i)
  assert.doesNotMatch(await read(), /even integers|exercise04BothContainments/)
})

test('the finite route needs just one inclusion and keeps its own proof', async t => {
  const page = await open(t)
  for (const scope of [/one conjugator/i, /every conjugator/i]) {
    await page.getByRole('link', { name: scope }).click()
    await page.getByText(/finite subgroup/i).first().press('Enter')
    await page.getByText(/same number of elements/i).waitFor()
    await page.getByText(/finiteConjugateInclusionGivesEquality/).waitFor()
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
    assert.equal(await page.evaluate(() => window.find('even integers')), false)
  }
})

const { execFileSync } = require('node:child_process')
const { readFileSync } = require('node:fs')

function rebuild(...options) {
  return execFileSync('python3', ['tools/study_revision.py', ...options], { encoding: 'utf8' }).trim()
}

test('reassemble twice and follow each reopened use to the changed hypothesis', async t => {
  const before = rebuild('--scope', 'one')
  const page = await open(t, before)
  const draft = page.getByRole('textbox', { name: /attempt/i })
  await draft.fill('An old line of reasoning.')
  await page.getByRole('button', { name: /save attempt/i }).click()
  const compare = () => rebuild('--scope', 'every', '--since', before.replace(/\.html$/, '.json'))
  const after = compare()
  const report = readFileSync(after, 'utf8')
  assert.equal(readFileSync(compare(), 'utf8'), report)
  assert.doesNotMatch(report, /An old line of reasoning/)
  await page.goto(pathToFileURL(after).href)
  assert.equal(await draft.inputValue(), '')
  await page.getByText(/inspect.*changes/i).press('Enter')
  const read = await page.getByRole('main').innerText()
  assert.match(read, /retired.*one.*every/i)
  for (const role of ['witness', 'proof', 'exercise', 'hint', 'join', 'lesson']) {
    assert.match(read, new RegExp(role + '.*recheck.*hypothesis', 'i'))
  }
  assert.match(read, /finite.*unchanged/i)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await page.getByRole('link', { name: /one conjugator/i }).click()
  await page.getByRole('button', { name: /resume saved/i }).click()
  assert.equal(await draft.inputValue(), 'An old line of reasoning.')
})

test('the rebuilt inspector preserves both orbit proofs and their return links', async t => {
  const prior = rebuild('--route', 'orbit-counting')
  const entry = rebuild('--route', 'orbit-counting', '--since', prior.replace(/\.html$/, '.json'))
  const page = await open(t, entry)
  const draft = page.getByRole('textbox')
  await draft.fill('Which piece contains a point?')
  for (const [letter, endpoint] of [['A', 'countFirst'], ['B', 'splitFirst']]) {
    const solution = page.getByText(new RegExp('^Proof ' + letter + ' ·'))
    await solution.press('Enter')
    await page.getByText(new RegExp('^Evidence for ' + letter)).press('Enter')
    await page.getByText(new RegExp('Arche.OrbitCounting.' + endpoint)).waitFor()
    assert.match(await page.getByRole('main').innerText(), /worked answer · unchanged/i)
    await page.getByRole('link', { name: /return.*attempt/i }).press('Enter')
    assert.equal(await draft.inputValue(), 'Which piece contains a point?')
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
    await solution.press('Enter')
  }
})


test('a misplaced answer stays closed even in a direct visit to an edited page', async t => {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage()
  page.setDefaultTimeout(3000)
  const errors = []
  page.on('pageerror', error => errors.push(error.message))
  const source = readFileSync('library/study/conjugators.html', 'utf8')
  const broken = source.replace('<div data-scope="one">', 'TEMP')
    .replace('<div data-scope="every">', '<div data-scope="one">')
    .replace('TEMP', '<div data-scope="every">')
  await page.route('https://study.invalid/**', route => {
    const path = new URL(route.request().url()).pathname
    return path === '/conjugators.html'
      ? route.fulfill({ contentType: 'text/html', body: broken })
      : route.fulfill({ path: 'library/study' + path })
  })
  await page.goto('https://study.invalid/conjugators.html?scope=every')
  assert.equal(await page.getByText(/show solution/i).count(), 0)
  assert.equal(await page.getByRole('button', { name: /save attempt/i }).count(), 0)
  assert.match(await page.getByRole('main').innerText(), /question.*unavailable/i)
  await page.getByText(/finite subgroup/i).first().press('Enter')
  await page.getByText(/same number of elements/i).waitFor()
  assert.deepEqual(errors, [])
})
