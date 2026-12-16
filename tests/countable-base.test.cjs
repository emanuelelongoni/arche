const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true, lesson = 'countable-base') {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const p = await context.newPage()
  await p.goto(pathToFileURL('library/study/' + lesson + '.html').href + anchor)
  return p
}

const read = p => p.getByRole('main').innerText()
const follow = (p, name) => p.getByRole('link', { name }).press('Enter')
const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (p, term) => p.evaluate(t => window.find(t), term)

test('can I prepare a list before I know the point? Try, then move the centre', async t => {
  const p = await open(t)
  assert.match(await read(p), /x ∈ V ⊆ U/)
  assert.match(await read(p), /dense.*empty.*choice/is)
  assert.equal(await find(p, 'D × ℕ'), false)
  const note = p.getByRole('textbox', { name: /two directions/i })
  await note.fill('Small enough for U, but will I keep x?')
  await p.getByText(/^Hint 1/).press('Enter')
  assert.equal(await find(p, 'D × ℕ'), false)
  await p.getByText(/^Hint 2/).press('Enter')
  assert.equal(await find(p, 'd(y, a)'), false)
  const reveal = p.getByText(/^Build the list/)
  await reveal.press('Enter')
  assert.match(await read(p), /D × ℕ.*d\(y, a\).*2r.*ε/s)
  await fits(p)
  await reveal.press('Enter')
  assert.equal(await find(p, 'D × ℕ'), false)
  await follow(p, /retry both directions/i)
  assert.equal(await note.inputValue(), 'Small enough for U, but will I keep x?')
})

for (const scripted of [true, false]) {
  test('skip the map, recover marks and test a different quantifier, scripts ' + scripted, async t => {
    const p = await open(t, '#maps', scripted)
    await p.getByRole('radio', { name: /know open balls/i }).check()
    assert.doesNotMatch(await read(p), /small disc/)
    await p.getByText(/^Reverse hint 1/).press('Enter')
    assert.doesNotMatch(await read(p), /selector/)
    await p.getByText(/^Reverse hint 2/).press('Enter')
    await p.getByText(/^Recover the marks/).press('Enter')
    assert.match(await read(p), /nonempty.*countable choice.*selector.*empty family/is)
    await follow(p, /test a local list/i)
    assert.match(p.url(), /#local$/)
    assert.doesNotMatch(await read(p), /flip/)
    await p.getByText(/^Local hint 1/).press('Enter')
    await p.getByText(/^Local hint 2/).press('Enter')
    await p.getByText(/^Compare the lists/).press('Enter')
    assert.match(await read(p), /singleton.*uncountable.*dense/is)
    await fits(p)
    await follow(p, /try the map/i)
    assert.equal(await p.getByRole('textbox', { name: /two directions/i }).inputValue(), '')
  })
}

for (const scripted of [true, false]) {
  test('from the Count challenge, change the request and return to the exact attempt, scripts ' + scripted, async t => {
    const p = await open(t, '#boundary', scripted, 'evaluation')
    const old = p.getByRole('textbox', { name: /boundary tests/i })
    await old.fill('Must I encode every beat?')
    const [page] = await Promise.all([p.waitForEvent('popup'), follow(p, /finite requests/i)])
    await page.waitForLoadState()
    assert.match(page.url(), /countable-base.html#signals$/)
    const practice = page.getByRole('region', {name: /signal/i})
    assert.match(await practice.innerText(), /discrete.*prefix/is)
    assert.doesNotMatch(await practice.innerText(), /flip/)
    const attempt = page.getByRole('textbox', {name: /signal/i})
    await attempt.fill('Could a different code work at each length?')
    await page.getByText(/^Signal hint 1/).press('Enter')
    assert.doesNotMatch(await practice.innerText(), /flip/)
    await page.getByText(/^Signal hint 2/).press('Enter')
    await page.getByText(/^Check the signals/).press('Enter')
    assert.match(await practice.innerText(), /flip.*countable.*dense.*second countable/is)
    await fits(page)
    await follow(page, /return to the signal/i)
    assert.match(await attempt.inputValue(), /different code/)
    await page.close()
    assert.match(await old.inputValue(), /every beat/)
    assert.doesNotMatch(await read(p), /flip/)
    await p.getByText(/^Solve the three/).press('Enter')
    assert.match(await read(p), /flip/)
    await fits(p)
  })
}

test('follow each argument from the evidence disclosure and resume the exact test', async t => {
  const page = await open(t, '#signals')
  assert.equal(await find(page, 'moveCentre'), false)
  await page.getByText(/^Sources and evidence/).press('Enter')
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [
    ['Marked balls', /top\.base\.construct/],
    ['Choosing marks', /top\.base\.choose/],
    ['Singleton test', /top\.base\.local\.witness/],
    ['Signal solution', /x\.top\.base\.signals\.solution/],
    ['Diagonal', /Arche\.Evaluation\.countFailure/],
    ['Proof guide', /M066\.q08/],
    ['Lean source', /theorem moveCentre/],
    ['Import checks', /import Arche/]
  ]) {
    const link = page.getByRole('link', {name: label, exact: true})
    const href = await link.getAttribute('href')
    const body = await readFile(new URL(href, page.url()), 'utf8')
    assert.match(body, expected)
  }
  await fits(page)
  await follow(page, /resume the signal request/i)
  assert.match(page.url(), /#signal-note$/)
})

test('after the prefix argument compare a fixed sensor, then return to the signal', async t => {
  const page = await open(t, '#signals')
  const note = page.getByRole('textbox', {name: /signal/i})
  await note.fill('Keep n fixed before choosing the word.')
  await page.getByText(/^Check the signals/).press('Enter')
  const [sensor] = await Promise.all([page.waitForEvent('popup'), follow(page, /moving sensor/i)])
  await sensor.waitForLoadState()
  assert.match(sensor.url(), /family.html#diagonal$/)
  assert.match(await read(sensor), /fixed x/i)
  assert.equal(await find(sensor, '2tx'), false)
  await sensor.close()
  await follow(page, /return to the signal/i)
  assert.match(await note.inputValue(), /Keep n/)
})

test('a cold signal reader can recover the singleton implication without opening the map construction', async t => {
  const page = await open(t, '#signals')
  await page.getByText(/^Check the signals/).press('Enter')
  await follow(page, /review the singleton argument/i)
  assert.match(page.url(), /#local$/)
  await page.getByText(/^Compare the lists/).press('Enter')
  await follow(page, /review the selector argument/i)
  assert.match(page.url(), /#reverse$/)
  await page.getByText(/^Recover the marks/).press('Enter')
  assert.match(await read(page), /p\(V\) belongs to U/)
  assert.equal(await find(page, 'D × ℕ'), false)
  await follow(page, /resume the signal request/i)
  assert.match(page.url(), /#signal-note$/)
})
