const { test } = require('node:test')
const assert = require('node:assert/strict')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, suffix = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 800 } })
  page.setDefaultTimeout(2500)
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  t.after(() => assert.deepEqual(errors, []))
  await page.goto(pathToFileURL('library/study/zero-divisors.html').href + suffix)
  return page
}
const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name, { exact: true }).press('Enter')
const writing = page => page.getByRole('textbox', { name: /your (matrix )?attempt/i })
const narrow = async page => assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
const find = (page, text) => page.evaluate(s => window.find(s), text)

test('a change of convention puts a sentence at risk, with both boundary cases to decide', async t => {
  const page = await open(t)
  const task = await read(page)
  assert.match(task, /Roman.*Aluffi.*1 = 0.*ax.*a ≠ 0.*sentence.*repair/is)
  await writing(page).fill('Does the test need a second input?')
  assert.equal(await find(page, 'a(b − c)'), false)
  await reveal(page, 'First hint')
  assert.equal(await find(page, 'a(b − c)'), false)
  await reveal(page, 'Second hint')
  assert.equal(await find(page, '0 · 1'), false)
  await reveal(page, 'Show solution')
  assert.match(await read(page), /a\(b − c\).*ab − ac.*0 · 1.*singleton.*a ≠ 0.*1 = 0/is)
  await narrow(page)
})

const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const press = (page, name) => page.getByRole('button', { name }).press('Enter')

test('a saved detour returns to the sentence with the same hint and a fresh choice of solution', async t => {
  const page = await open(t)
  await page.getByLabel('I know injectivity').check()
  await writing(page).fill('Keep the ring fixed')
  await reveal(page, 'First hint')
  await follow(page, /visit addition/i)
  await press(page, /save attempt at this detour/i)
  await page.reload()
  assert.equal(await writing(page).inputValue(), '')
  await press(page, /resume saved attempt/i)
  assert.equal(await page.getByLabel('I know injectivity').isChecked(), true)
  assert.match(await page.locator(':focus').innerText(), /addition/i)
  assert.match(await read(page), /first hint.*other input/is)
  await follow(page, /return to my attempt/i)
  assert.equal(await writing(page).evaluate(node => node === document.activeElement), true)
  assert.equal(await writing(page).inputValue(), 'Keep the ring fixed')
  assert.equal(await find(page, 'a(b − c)'), false)
})

test('switching sides needs a new witness and a new attempt', async t => {
  const page = await open(t)
  await writing(page).fill('KEEP MY SENTENCE')
  await reveal(page, 'Second hint')
  await press(page, /^save attempt$/i)
  await follow(page, /try the matrix/i)
  assert.equal(await writing(page).inputValue(), '')
  assert.match(await read(page), /PN.*NP.*right/i)
  await press(page, /compare saved/i)
  assert.match(await read(page), /new context.*sentence.*second hint/is)
  await reveal(page, 'First hint')
  await reveal(page, 'Second hint')
  assert.equal(await find(page, 'NP = N'), false)
  await reveal(page, 'Show solution')
  assert.match(await read(page), /PN = 0.*NP = N.*QP = 0.*\(b − c\)a.*ba − ca/is)
  await narrow(page)
  await follow(page, /return to the sentence/i)
  await press(page, /resume saved attempt/i)
  assert.equal(await writing(page).inputValue(), 'KEEP MY SENTENCE')
  assert.equal(await find(page, 'NP = N'), false)
})

test('a direct matrix visit can inspect the proof without exposing the other solution', async t => {
  const page = await open(t, '?practice=matrix')
  assert.match(await read(page), /two-sided.*1 = 0.*ax.*xa/is)
  assert.equal(await find(page, 'QP = 0'), false)
  await reveal(page, 'Proofs and sources')
  assert.match(await read(page), /matrices.*rightTest/is)
  await press(page, /save exposure/i)
  await page.reload()
  await press(page, /resume saved attempt/i)
  assert.equal(await find(page, 'rightTest'), false)
  assert.match(await read(page), /help opened.*proofs and sources/i)
  await narrow(page)
})

test('without scripting the intact tasks, solutions, proof routes and returns remain available', async t => {
  const page = await open(t, '', false)
  assert.equal(await page.getByRole('textbox').count(), 2)
  assert.doesNotMatch(await read(page), /NP = N|a\(b − c\)/)
  await follow(page, /try the matrix/i)
  await page.getByText('Show solution', { exact: true }).last().press('Enter')
  assert.match(await read(page), /NP = N/)
  await follow(page, /return to the sentence/i)
  await page.getByText('Proofs and sources', { exact: true }).first().press('Enter')
  assert.match(await read(page), /leftTest.*romanTest/is)
  await narrow(page)
})

test('a public visit can inspect the printed occurrence and certificate without exporting the draft', async t => {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage()
  page.setDefaultTimeout(3000)
  await page.context().route('**/*', route => {
    const url = new URL(route.request().url())
    assert.equal(url.origin, 'https://study.invalid')
    assert.match(url.pathname, /^\/(library|lean)\//)
    const contentType = url.pathname.endsWith('.lean') ? 'text/plain' : undefined
    return route.fulfill({ path: '.' + url.pathname, contentType })
  })
  await page.goto('https://study.invalid/library/study/zero-divisors.html')
  await writing(page).fill('KEEP MY NOTE HERE')
  await reveal(page, 'Proofs and sources')
  for (const [link, expected] of [
    [/Roman III, printed/i, /R\.p021-024\.divisors/],
    [/Aluffi III/i, /A\.p142-145\.subtract/],
    [/Lean file/i, /theorem romanTest/],
    [/Roman’s exercise/i, /identity change sides/i],
  ]) {
    const popup = page.waitForEvent('popup')
    await follow(page, link)
    const other = await popup
    await other.waitForLoadState()
    const content = await other.locator('body').innerText()
    assert.match(content, expected)
    assert.doesNotMatch(content, /KEEP MY NOTE HERE/)
    await other.close()
    assert.equal(await writing(page).inputValue(), 'KEEP MY NOTE HERE')
  }
})
