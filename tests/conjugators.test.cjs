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

test('from the ruler to an undo test without opening the answer', async t => {
  const page = await open(t)
  await page.getByRole('link', { name: /undo/i }).press('Enter')
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /xHx⁻¹ ⊆ H/)
  assert.equal(await page.evaluate(() => window.find('normaliser')), false)
  const draft = page.getByRole('textbox')
  const idea = 'If I can carry a step forward can I bring it back?'
  await draft.fill(idea)
  await page.getByText(/^First hint/).press('Enter')
  await page.getByRole('button', { name: /save attempt/i }).press('Enter')
  await page.getByText(/revision 1 saved/i).waitFor()
  await page.reload()
  await page.getByRole('button', { name: /resume saved/i }).press('Enter')
  assert.equal(await draft.inputValue(), idea)
  assert.match(await read(), /help opened.*first hint/i)
  await page.getByText(/^Second hint/).press('Enter')
  await page.getByText(/^Show solution/).press('Enter')
  await page.getByText(/the normaliser/i).first().waitFor()
  assert.match(await read(), /q \+ 1\/2/)
  assert.match(await read(), /x⁻¹Hx ⊆ H/)
  await page.getByRole('link', { name: /back to your proposal/i }).press('Enter')
  assert.equal(await draft.evaluate(box => box === document.activeElement), true)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('two repairs take different hypotheses and leave the open proof in place', async t => {
  const page = await open(t, 'library/study/one-way.html')
  const draft = page.getByRole('textbox')
  await draft.fill('Can I test the inverse?')
  for (const [label, task, endpoint] of [
    [/one change/i, /one chosen g/, 'rationalAffineConjugationProperWithEqualCountableCardinality'],
    [/all changes/i, /every x ∈ G/, 'exercise04BothContainments'],
  ]) {
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: label }).press('Enter')
    const question = await popup
    question.setDefaultTimeout(3000)
    await question.getByText(task).first().waitFor()
    await question.getByText(/^Show solution/).press('Enter')
    await question.getByText(/^Evidence/).press('Enter')
    await question.getByText(endpoint).waitFor()
    await question.close()
    assert.equal(await draft.inputValue(), 'Can I test the inverse?')
  }
  await page.getByText(/^Compare the repairs/).press('Enter')
  assert.match(await page.getByRole('main').innerText(), /H is finite/)
  assert.match(await page.getByRole('main').innerText(), /for every x/)
  await page.getByRole('link', { name: /resume.*question/i }).press('Enter')
  assert.equal(await draft.evaluate(box => box === document.activeElement), true)
})

test('start with generators and distinguish an inverse letter from a positive word', async t => {
  const page = await open(t, 'library/study/one-way.html')
  await page.getByRole('link', { name: /generators/i }).press('Enter')
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /⟨d⟩/)
  assert.match(await read(), /symmetric/)
  await page.getByText(/^Recall generated/).press('Enter')
  await page.getByText(/^Generator hint 1/).press('Enter')
  assert.equal(await page.evaluate(() => window.find('normaliser')), false)
  await page.getByText(/^Generator hint 2/).press('Enter')
  await page.getByText(/^Check the letters/).press('Enter')
  assert.match(await read(), /d⁻¹ ∈ ⟨d⟩/)
  assert.match(await read(), /⟨d, t₁⟩/)
  assert.match(await read(), /⟨T⟩ ⊆/)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('offline without scripts, the coset challenge gives both directions and a strict example', async t => {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled: false, viewport: { width: 320, height: 720 } })
  page.setDefaultTimeout(2500)
  await page.context().setOffline(true)
  await page.goto(pathToFileURL('library/study/one-way.html').href)
  await page.getByRole('link', { name: /cosets/i }).press('Enter')
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /xH ⊆ Hx/)
  assert.doesNotMatch(await read(), /normaliser|t₁d ∉ dH/)
  for (const summary of [/^Coset hint 1/, /^Coset hint 2/, /^Check the cosets/]) {
    await page.getByText(summary).press('Enter')
  }
  assert.match(await read(), /t₁d ∉ dH/)
  assert.match(await read(), /xH = Hx/)
  await page.getByRole('link', { name: /return.*ruler/i }).press('Enter')
  assert.match(page.url(), /#question$/)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('reassembled reading returns from the subgroup tests and exposes the checked proof map', async t => {
  const page = await open(t, rebuild('--route', 'one-way'))
  const draft = page.getByRole('textbox')
  await draft.fill('Do we keep the identity?')
  await page.getByText(/^Recall the subgroup tests/).press('Enter')
  await page.getByRole('link', { name: /resume.*proposal/i }).press('Enter')
  assert.equal(await draft.inputValue(), 'Do we keep the identity?')
  await page.getByText(/^Show solution/).press('Enter')
  await page.getByText(/^Evidence for the ruler/).press('Enter')
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /OneWay.reversible/)
  assert.match(await read(), /OneWay.inverseTest/)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await page.getByText(/inspect the changes/i).press('Enter')
  assert.match(await read(), /Question for every conjugator/)
  await page.getByRole('button', { name: /save attempt/i }).press('Enter')
  await page.getByRole('button', { name: /compare saved/i }).press('Enter')
  assert.match(await read(), /subgroup tests.*solution/i)
})

test('a bookmark without a practice comparison still gives control over older wordings', async t => {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage()
  page.setDefaultTimeout(2500)
  const original = readFileSync('library/study/conjugators.html', 'utf8')
  let html = original
  await page.route('https://study.invalid/**', route => {
    const path = new URL(route.request().url()).pathname
    return path === '/conjugators.html'
      ? route.fulfill({ contentType: 'text/html', body: html })
      : route.fulfill({ path: 'library/study' + path })
  })
  await page.goto('https://study.invalid/conjugators.html?scope=every')
  const press = name => page.getByRole('button', { name }).press('Enter')
  await page.getByRole('textbox').first().fill('private-166')
  await press(/save attempt/i)
  html = original.replace('Explain both uses', 'Describe both uses')
  await page.reload()
  await press(/resume saved/i)
  await page.getByText(/question has changed/i).waitFor()
  const file = page.waitForEvent('download')
  page.once('dialog', dialog => dialog.accept())
  await press(/download other versions/i)
  assert.match(readFileSync(await (await file).path(), 'utf8'), /private-166/)
  page.once('dialog', dialog => dialog.accept())
  await press(/discard other versions/i)
  html = original
  await page.reload()
  await press(/resume saved/i)
  assert.equal(await page.getByRole('textbox').first().inputValue(), '')
})
