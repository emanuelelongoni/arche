// Run from the checkout root with Playwright as in library/study/README.md.
const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function openQuestion(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 740 } })
  page.setDefaultTimeout(3000)
  const errors = []
  page.on('pageerror', error => errors.push(error))
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  t.after(() => assert.deepEqual(errors, []))
  await page.goto(pathToFileURL('library/study/product-test.html').href)
  return page
}

const read = page => page.getByRole('main').innerText()
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

async function stillOpen(page) {
  // Chromium Find folds ℤ to the z in zero. Check the symbol literally.
  assert.doesNotMatch(await read(page), /ℤ/)
  for (const clue of ['every source', 'all sources', 'infinite cyclic', 'integers', 'evaluation at']) {
    assert.equal(await page.evaluate(term => window.find(term), clue), false, clue)
  }
}

test('blind entry gives a reason to test global elements and leaves the verdict open', async t => {
  const page = await openQuestion(t)
  const question = await read(page)
  assert.match(question, /fixture/i)
  assert.match(question, /unassessed/i)
  assert.match(question, /exactly one code.*global element/is)
  await page.getByRole('img', { name: /1.*P.*X.*Y/ }).waitFor()
  assert.match(question, /p₁ ∘ u = a/)
  assert.match(question, /p₂ ∘ u = b/)
  assert.match(question, /homomorphisms/i)
  assert.doesNotMatch(question, /source rule|S → X|integers/i)
  await page.getByRole('textbox', { name: /prediction/i }).fill('What if I need the left lamp alone?')
  assert.equal(await page.evaluate(() => window.find('missed request')), false)
  await stillOpen(page)
  await fits(page)
})

test('staged help narrows the search without solving it or naming either repair', async t => {
  const page = await openQuestion(t)
  await page.getByText(/hint 1/i).press('Enter')
  await page.getByText(/add.*zero/i).waitFor()
  assert.doesNotMatch(await read(page), /P = 1|missed request/i)
  await stillOpen(page)
  await page.getByText(/hint 2/i).press('Enter')
  await page.getByText(/P = 1/).waitFor()
  assert.equal(await page.evaluate(() => window.find('missed request')), false)
  await stillOpen(page)
})

test('a desk passes the proposed test but cannot supply the requested pair', async t => {
  const page = await openQuestion(t)
  const attempt = page.getByRole('textbox', { name: /prediction/i })
  await attempt.fill('I counted one possible code.')
  await page.getByText(/try the desk/i).press('Enter')
  await page.getByRole('heading', { name: /passes/i }).waitFor()
  assert.match(await read(page), /only.*\(0, 0\)/is)
  const report = page.getByRole('status')
  assert.match(await report.innerText(), /\(1, 0\).*missed request/is)
  await page.getByRole('checkbox', { name: /left/i }).press('Space')
  assert.match(await report.innerText(), /\(0, 0\).*one code/is)
  await page.getByRole('checkbox', { name: /right/i }).press('Space')
  assert.match(await report.innerText(), /\(0, 1\).*missed request/is)
  await page.getByRole('checkbox', { name: /left/i }).press('Space')
  assert.match(await report.innerText(), /\(1, 1\).*missed request/is)
  await stillOpen(page)
  await fits(page)
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.equal(await attempt.inputValue(), 'I counted one possible code.')
  assert.equal(await attempt.evaluate(el => document.activeElement === el), true)
})

test('a reader can propose a rule covering all sources without being shown the other repair', async t => {
  const page = await openQuestion(t)
  await page.getByText(/propose a new test/i).press('Enter')
  const source = page.getByRole('textbox', { name: /source rule/i })
  for (const rule of ['Every group', 'all sources', 'all objects', 'all groups S', 'every S']) {
    await source.fill(rule)
    await source.press('Enter')
    const verdict = await page.getByRole('status').innerText()
    assert.match(verdict, /fixture match/i)
    assert.match(verdict, /any category/i)
    assert.match(verdict, /each.*exactly one/is)
    assert.doesNotMatch(await read(page), /ℤ|integer|infinite cyclic|mastered/i)
  }
  await fits(page)
})

test('the infinite cyclic probe survives grading on its own terms, only for groups', async t => {
  const page = await openQuestion(t)
  await page.getByText(/propose a new test/i).press('Enter')
  const source = page.getByRole('textbox', { name: /source rule/i })
  for (const answer of ['ℤ', 'Z', '(ℤ, +)', 'infinite cyclic group', 'the integers']) {
    await source.fill(answer)
    await page.getByRole('button', { name: /check.*rule/i }).press('Enter')
    const verdict = await page.getByRole('status').innerText()
    assert.match(verdict, /fixture match/i)
    assert.match(verdict, /groups only/i)
    assert.match(verdict, /1/)
    assert.equal(await source.inputValue(), answer)
    assert.doesNotMatch(await read(page), /all sources|every source|mastered/i)
  }
  await fits(page)
})

test('revising a source invalidates the verdict and a near match is left open', async t => {
  const page = await openQuestion(t)
  await page.getByText(/propose a new test/i).press('Enter')
  const source = page.getByRole('textbox', { name: /source rule/i })
  await source.fill('all sources')
  await source.press('Enter')
  assert.match(await read(page), /fixture match/i)
  for (const other of ['ℤ/2ℤ', 'not all sources', 'ℤ × ℤ']) {
    await source.fill(other)
    assert.equal(await page.getByRole('status').count(), 0)
    await source.press('Enter')
    assert.match(await page.getByRole('status').innerText(), /ungraded/i)
    assert.doesNotMatch(await read(page), /fixture match|incorrect/i)
    assert.equal(await source.inputValue(), other)
  }
})

test('the terminal source fails for this purpose in groups without disclosing a repair', async t => {
  const page = await openQuestion(t)
  await page.getByText(/propose a new test/i).press('Enter')
  const source = page.getByRole('textbox', { name: /source rule/i })
  for (const answer of ['1', 'trivial group', 'terminal object']) {
    await source.fill(answer)
    await source.press('Enter')
    assert.match(await page.getByRole('status').innerText(), /fails.*groups.*\(1, 0\)/is)
    await stillOpen(page)
  }
})

test('a repair hint leaves both answers hidden until comparison, with a way back', async t => {
  const page = await openQuestion(t)
  const attempt = page.getByRole('textbox', { name: /prediction/i })
  await attempt.fill('Can one source work?')
  await page.getByText(/propose a new test/i).press('Enter')
  await page.getByText(/hint.*source/i).press('Enter')
  await page.getByText(/can you prescribe/i).waitFor()
  await stillOpen(page)
  const compare = page.getByText(/compare two repairs/i)
  await compare.press('Enter')
  await page.getByRole('heading', { name: /every source/i }).waitFor()
  await page.getByRole('heading', { name: /integers/i }).waitFor()
  assert.match(await read(page), /not.*proof/i)
  await fits(page)
  await page.getByRole('link', { name: /back.*notes/i }).press('Enter')
  assert.equal(await attempt.evaluate(el => document.activeElement === el), true)
  assert.equal(await attempt.inputValue(), 'Can one source work?')
  await compare.press('Enter')
  await page.getByRole('heading', { name: /integers/i }).waitFor({ state: 'hidden' })
  await stillOpen(page)
})

test('offline without scripting, examples and the scope of the draft remain readable', async t => {
  const page = await openQuestion(t, false)
  assert.equal(await page.getByRole('button', { name: /check.*rule/i }).count(), 0)
  assert.doesNotMatch(await read(page), /ℤ|every source/i)
  await page.getByText(/try the desk/i).press('Enter')
  assert.match(await read(page), /\(1, 0\).*existence/is)
  await page.getByText(/propose a new test/i).press('Enter')
  await page.getByText(/compare two repairs/i).press('Enter')
  assert.match(await read(page), /every source.*ℤ/is)
  await page.getByText(/sources and scope/i).press('Enter')
  assert.match(await read(page), /smith.*12\.1/is)
  assert.match(await read(page), /no.*certificate/is)
  const definition = page.getByRole('link', { name: /draft definition/i })
  const file = new URL(await definition.getAttribute('href'), page.url())
  const { readFile } = require('node:fs/promises')
  assert.match(await readFile(file, 'utf8'), /^id: cat\.products\.binary$/m)
  await fits(page)
})

test('the worked desk and a private proposal can be compared together', async t => {
  const page = await openQuestion(t)
  await page.getByText(/try the desk/i).press('Enter')
  await page.getByText(/propose a new test/i).press('Enter')
  const source = page.getByRole('textbox', { name: /source rule/i })
  await source.fill('ℤ')
  await source.press('Enter')
  assert.match(await page.getByRole('status', { name: /rule/i }).innerText(), /fixture match/i)
  assert.match(await page.getByRole('status', { name: /desk/i }).innerText(), /missed request/i)
  await page.reload()
  await stillOpen(page)
  await page.getByText(/propose a new test/i).press('Enter')
  assert.equal(await source.inputValue(), '')
  assert.doesNotMatch(await read(page), /fixture match/i)
})
