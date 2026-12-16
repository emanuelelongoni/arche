const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function openQuestion(t, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/cofinal-stages.html').href)
  return page
}

const read = page => page.getByRole('main').innerText()
const narrow = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = element => element.evaluate(field => field === document.activeElement)

test('the intact choice comes before the two hints and a pair of different completions', async t => {
  const page = await openQuestion(t)
  const attempt = page.getByRole('textbox', { name: /prediction/i })
  await attempt.fill('Would 8 be late enough to check 3?')
  assert.match(await read(page), /powers of two/i)
  assert.match(await read(page), /factorials/i)
  assert.doesNotMatch(await read(page), /cofinal/i)
  await page.getByText(/first hint.*sheet/i).press('Enter')
  assert.equal(await page.evaluate(() => window.find('only 3 red')), false)
  await page.getByText(/second hint.*sheet/i).press('Enter')
  assert.match(await read(page), /prime/i)
  assert.doesNotMatch(await read(page), /only 3 red/i)
  await page.getByText(/compare the two files/i).press('Enter')
  assert.match(await read(page), /only 3 red/i)
  assert.match(await read(page), /d!/i)
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.ok(await focused(attempt))
  assert.ok(await narrow(page))
})

test('both entries keep the endpoints and permit an independent check of the upper bound', async t => {
  const page = await openQuestion(t)
  assert.match(await read(page), /sets.*functions/i)
  await page.getByRole('radio', { name: /know composition/i }).press('Space')
  assert.doesNotMatch(await read(page), /sets.*functions/i)
  assert.match(await read(page), /D\(i\).*→.*X/)
  await page.getByRole('textbox', { name: /extension/i }).fill('Use a sheet above both choices.')
  await page.getByText(/compare two choices/i).press('Enter')
  await page.getByRole('img', { name: /i.*j.*k.*u.*X/ }).waitFor()
  const argument = await read(page)
  assert.match(argument, /D\(i, u\)/)
  assert.match(argument, /identity/i)
  assert.match(argument, /unique/i)
  assert.doesNotMatch(argument, /only 3 red/)
  await page.getByText(/colimit test/i).press('Enter')
  assert.match(await read(page), /factor/i)
  await page.getByText(/duplicate a stage/i).press('Enter')
  assert.match(await read(page), /red.*blue/i)
  assert.ok(await narrow(page))
})

for (const javaScript of [true, false]) {
  test('the field detour returns to the grid before the answer, scripts ' + javaScript, async t => {
    const page = await openQuestion(t, javaScript)
    const grid = page.getByRole('textbox', { name: /grid/i })
    await grid.fill('Can I go to (5,5)?')
    const popup = page.waitForEvent('popup')
    await page.getByRole('link', { name: /field tower/i }).press('Enter')
    const field = await popup
    await field.getByRole('heading', { name: /eight elements/i }).waitFor()
    await field.close()
    await page.getByRole('link', { name: /resume.*grid/i }).press('Enter')
    assert.ok(await focused(grid))
    assert.equal(await grid.inputValue(), 'Can I go to (5,5)?')
    await page.getByText(/hint 1.*grid/i).press('Enter')
    assert.doesNotMatch(await read(page), /\(6, 5\)/)
    await page.getByText(/hint 2.*grid/i).press('Enter')
    assert.doesNotMatch(await read(page), /\(6, 5\)/)
    await page.getByText(/compare the grid/i).press('Enter')
    assert.match(await read(page), /\(6, 5\)/)
    assert.match(await read(page), /incomparable|neither reaches/i)
    assert.doesNotMatch(await read(page), /only 3 red/)
    await page.getByText(/degrees and inclusions/i).press('Enter')
    assert.match(await read(page), /K\(3\)/)
    assert.ok(await narrow(page))
  })
}

test('reviewers can trace each distinct argument and the two printed definitions offline', async t => {
  const page = await openQuestion(t)
  const { readFile } = require('node:fs/promises')
  await page.getByText(/sources and evidence/i).press('Enter')
  for (const [label, expected] of [
    [/Smith.*definitions/i, 'S.p190-193.colimit'],
    [/Roman.*11.19/i, 'F.x11.19.answer'],
    [/two completions/i, 'Arche.CofinalStages.lostColour'],
    [/factorial argument/i, 'Arche.CofinalStages.factorialExtension'],
    [/extension proof/i, 'Arche.CofinalStages.extension'],
    [/universal property/i, 'Arche.CofinalStages.colimitTest'],
    [/two copies/i, 'Arche.CofinalStages.duplicate'],
    [/grid solution/i, 'Arche.CofinalStages.grid'],
    [/field application/i, 'Arche.CofinalStages.fieldReturn'],
    [/Lean source/i, 'theorem independent'],
    [/replay guide/i, 'cofinal_stages.lean'],
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.ok(await narrow(page))
})
