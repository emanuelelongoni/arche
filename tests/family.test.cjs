const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function visit(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 700 } })
  page.setDefaultTimeout(3000)
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  await page.goto(pathToFileURL('library/study/family.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (page, term) => page.evaluate(t => window.find(t), term)

test('at a fixed sensor, try the whole test before asking how to move it', async t => {
  const p = await visit(t)
  assert.match(await read(p), /pointwise/i)
  assert.match(await read(p), /ordinary product/i)
  assert.equal(await find(p, '2tx'), false)
  const notes = p.getByRole('textbox', { name: /sensor/i })
  await notes.fill('I can check each fixed point.')
  await p.getByText(/^Hint 1 ·/).press('Enter')
  assert.equal(await find(p, '2tx'), false)
  await p.getByText(/^Hint 2 ·/).press('Enter')
  assert.match(await read(p), /2tx/)
  assert.equal(await find(p, 't ≠ 0'), false)
  const answer = p.getByText(/^Move both/)
  await answer.press('Enter')
  assert.match(await read(p), /t ≠ 0.*1/s)
  assert.match(await read(p), /continuous.*pointwise/s)
  await fits(p)
  await answer.press('Enter')
  assert.equal(await find(p, 't ≠ 0'), false)
  await follow(p, /retry the sensor/i)
  assert.match(await notes.inputValue(), /fixed point/)
})

test('from the compact-open challenge, the shrinking step is available where needed', async t => {
  for (const scripted of [true, false]) {
    const p = await visit(t, '#rectangle', scripted)
    const problem = p.getByRole('region', {name: /rectangle/i})
    assert.match(await problem.innerText(), /compact.*Hausdorff/s)
    assert.match(await problem.innerText(), /S\(K, U\)/)
    await p.getByText(/^Rectangle hint 1/).press('Enter')
    assert.doesNotMatch(await problem.innerText(), /closure/)
    await p.getByText(/^Rectangle hint 2/).press('Enter')
    assert.match(await problem.innerText(), /closure/)
    await p.getByText(/^Build the rectangle/).press('Enter')
    assert.match(await problem.innerText(), /V × S\(K, U\)/)
    assert.match(await problem.innerText(), /x ∈ V ⊆ K ⊆ f⁻¹\(U\)/)
    await fits(p)
    await follow(p, /retry the sensor/i)
    assert.match(p.url(), /#trial$/)
  }
})

for (const scripted of [true, false]) {
  test(`cold logbook detour keeps both names and the untried sensor clear, scripts ${scripted}`, async t => {
    const p = await visit(t, '#transpose', scripted)
    const notes = p.getByRole('textbox', { name: /directions/i })
    const trial = p.getByRole('textbox', { name: /sensor/i })
    await notes.fill('Which letter is the family?')
    assert.equal(await trial.inputValue(), '')
    const navigation = p.getByRole('region', { name: /two directions/i })
    const [book] = await Promise.all([p.waitForEvent('popup'), follow(p, /logbook in sets/i)])
    await book.waitForLoadState()
    assert.match(book.url(), /evaluation\.html#point-first$/)
    assert.doesNotMatch(await read(book), /go back to your first rule|keep both round trips in view/i)
    assert.doesNotMatch(await read(book), /g\(z\)\(x\)/)
    const order = book.getByRole('textbox', {name: /input order/i})
    await order.fill('Hold z fixed.')
    await book.getByText(/^Check the order/).press('Enter')
    assert.match(await read(book), /L\(x, z\) = g\(z\)\(x\)/)
    await fits(book)
    await follow(book, /return to your input order/i)
    assert.equal(await order.inputValue(), 'Hold z fixed.')
    await follow(book, /family challenge/i)
    assert.match(book.url(), /#family$/)
    await book.close()
    assert.match(await navigation.innerText(), /family a.*family g.*log g.*log L/is)
    assert.equal(await notes.inputValue(), 'Which letter is the family?')
    await follow(p, /test a new calibration/i)
    await p.getByText(/^Compare the two/).press('Enter')
    assert.doesNotMatch(await read(p), /compare with your original prediction/i)
    await follow(p, /try or revisit the sensor/i)
    assert.match(p.url(), /#diagonal$/)
    assert.equal(await trial.inputValue(), '')
    await fits(p)
  })
}

test('from sets, keep the point first and decide which direction needs local compactness', async t => {
  const p = await visit(t, '#transpose')
  await p.getByText(/^Take a family/).press('Enter')
  assert.match(await read(p), /a\(z\)\(x\)/)
  assert.equal(await find(p, 'Tube Lemma'), false)
  await p.getByText(/^Take a log/).press('Enter')
  assert.match(await read(p), /Tube Lemma.*K × \{z\}.*V × W/s)
  await fits(p)
  await follow(p, /test a new calibration/i)
  assert.match(p.url(), /#return$/)
  assert.equal(await find(p, 't + t = 2t'), false)
  await p.getByText(/^Practice hint 1/).press('Enter')
  await p.getByText(/^Practice hint 2/).press('Enter')
  await p.getByText(/^Compare the two/).press('Enter')
  assert.match(await read(p), /2t.*continuous.*zero/s)
  await fits(p)
  await follow(p, /retry the sensor/i)
  assert.match(p.url(), /#trial$/)
})

test('local tests apply at zero even if no continuity elsewhere is given', async t => {
  const p = await visit(t, '#return')
  const practice = p.getByRole('region', {name: /in motion/i})
  await p.getByText(/^Compare the two/).press('Enter')
  assert.match(await practice.innerText(), /both coordinates.*at zero.*\(b\(0\), 0\)/is)
  await p.getByText(/^Move both/).press('Enter')
  const sensor = p.getByRole('region', {name: /in step/i})
  assert.match(await sensor.innerText(), /inverse image.*neighbourhood.*\{0\}/is)
  assert.match(await sensor.innerText(), /at zero.*\(f₀, 0\).*composite/is)
  await fits(p)
})

test('direct access protects both solutions and gives a public route to the exact proof', async t => {
  const p = await visit(t)
  await follow(p, /start at the rectangle/i)
  assert.match(p.url(), /#rectangle$/)
  assert.equal(await find(p, '2tx'), false)
  assert.equal(await find(p, 'V × S(K, U)'), false)
  await p.getByText(/^Sources and evidence/).press('Enter')
  assert.match(await read(p), /105.*106.*5\.6/s)
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [
    ['Rectangle proof', /top\.family\.shrink/],
    ['Indexed product test', /fld\.frobenius\.indexed-product/],
    ['Continuity at a point', /ContinuousAt\.prodMk/],
    ['Pointwise failure', /top\.family\.pointwise\.witness/],
    ['Lean source', /theorem rectangle/],
    ['Import checks', /pointwiseFails/],
    ['Source map', /B\.p102-105\.family/],
    ['Proof guide', /#260/]
  ]) {
    const link = p.getByRole('link', {name: label, exact: true})
    const href = await link.getAttribute('href')
    const body = await readFile(new URL(href, p.url()), 'utf8')
    assert.match(body, expected)
  }
  await fits(p)
  await follow(p, /back to my rectangle/i)
  assert.match(p.url(), /#box$/)
})
