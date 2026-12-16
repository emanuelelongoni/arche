const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function visit(t, javaScriptEnabled = true, anchor = '') {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/swap-field.html').href + anchor)
  return page
}
const read = page => page.getByRole('main').innerText()
const narrow = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = box => box.evaluate(field => field === document.activeElement)
const press = (page, label) => page.getByText(label).press('Enter')

test('a first attempt at the swap survives both hints and the field calculation', async t => {
  const page = await visit(t)
  const box = page.getByRole('textbox', { name: /prediction/i })
  await box.fill('Could squaring preserve the spare line?')
  assert.match(await read(page), /separable/i)
  assert.equal(await page.evaluate(() => window.find('ω + ω² = 1')), false)
  await press(page, /hint 1.*swap/i)
  assert.match(await read(page), /non-zero/i)
  assert.doesNotMatch(await read(page), /ω \+ ω² = 1/)
  await press(page, /hint 2.*swap/i)
  assert.match(await read(page), /ω⁴/)
  await press(page, /solve.*swap/i)
  const proof = await read(page)
  assert.match(proof, /ω \+ ω² = 1/)
  assert.match(proof, /Φ\(b, a\)/)
  assert.match(proof, /diagonal/i)
  assert.match(proof, /derivative/i)
  assert.ok(await narrow(page))
  await page.getByRole('link', { name: /return.*prediction/i }).press('Enter')
  assert.ok(await focused(box))
  assert.equal(await box.inputValue(), 'Could squaring preserve the spare line?')
})

for (const scripts of [true, false]) {
  test('the trace practice leads back to the involution problem, scripts ' + scripts, async t => {
    const page = await visit(t, scripts, '#practice')
    const idea = page.getByRole('textbox', { name: /proposal/i })
    await idea.fill('Weight the input to keep one.')
    await press(page, /hint 1.*projection/i)
    assert.doesNotMatch(await read(page), /P\(ω²\) = 0/)
    await press(page, /hint 2.*projection/i)
    assert.match(await read(page), /ω³/)
    await press(page, /check.*projection/i)
    assert.match(await read(page), /P\(ω\) = 1/)
    assert.match(await read(page), /P\(ω²\) = 0/)
    assert.match(await read(page), /P\(F\(ω\)\)/)
    assert.doesNotMatch(await read(page), /2P − I = I/)
    await page.getByRole('link', { name: /back.*involution/i }).press('Enter')
    const note = page.getByRole('textbox', { name: /involution test/i })
    assert.ok(await focused(note))
    await note.fill('What happens to 2?')
    await press(page, /check.*involution/i)
    assert.match(await read(page), /2P − I = I/)
    assert.match(await read(page), /N² = 0/)
    await page.getByRole('link', { name: /return.*proposal/i }).press('Enter')
    assert.ok(await focused(idea))
    assert.equal(await idea.inputValue(), 'Weight the input to keep one.')
    assert.ok(await narrow(page))
  })
}

test('a reader who knows the three lines can skip straight to the field, then open a reversible detour', async t => {
  const page = await visit(t)
  await page.getByRole('radio', { name: /know the three lines/i }).press('Space')
  await press(page, /solve.*swap/i)
  assert.doesNotMatch(await read(page), /other diagonal/i)
  assert.match(await read(page), /aω \+ bω²/)
  const trial = page.getByRole('textbox', { name: /proposal/i })
  await trial.fill('Check the two inputs separately.')
  const popup = page.waitForEvent('popup')
  await page.getByRole('link', { name: /another average/i }).press('Enter')
  const detour = await popup
  await detour.getByRole('heading', { name: /average/i }).first().waitFor()
  await detour.close()
  await page.getByRole('link', { name: /resume.*trace/i }).press('Enter')
  assert.ok(await focused(trial))
  assert.equal(await trial.inputValue(), 'Check the two inputs separately.')
  assert.ok(await narrow(page))
})

test('the inherited obstruction, both books and the new arguments can be inspected offline', async t => {
  const page = await visit(t, false)
  const { readFile } = require('node:fs/promises')
  await press(page, /sources and proofs/i)
  for (const [label, expected] of [
    [/original witness/i, 'grp.extensions.false-maschke-in-any-characteristic.witness'],
    [/exercise 8/i, 'x.grp.extensions.representations-and-maschke.08.solution'],
    [/Roman I .*7.23/, 'L.x7.23.answer'],
    [/Roman IV .*11.3/, 'F.p204-207.four'],
    [/basis proof/i, 'Arche.SwapField.square'],
    [/complement proof/i, 'Arche.SwapField.transport'],
    [/separability proof/i, 'Arche.SwapField.separate'],
    [/weighted trace/i, 'Arche.SwapField.weighted'],
    [/involution witness/i, 'Arche.SwapField.recipe'],
    [/Lean source/i, 'theorem imageKernel'],
    [/proof guide/i, 'swap_field.lean'],
  ]) {
    const link = page.getByRole('link', { name: label })
    const body = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
    assert.ok(body.includes(expected), String(label))
  }
  assert.ok(await narrow(page))
})
