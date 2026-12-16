const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function visit(t, anchor, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 700 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.context().setOffline(true)
  await page.goto(pathToFileURL('library/study/vanishing.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

for (const scripts of [true, false]) {
  test('try the complex question before seeing the generator, scripts ' + scripts, async t => {
    const page = await visit(t, '#dots', scripts)
    const note = page.getByRole('textbox', { name: /my two dots/i })
    const task = await page.getByRole('region', { name: /two dots/i }).innerText()
    assert.match(task, /P = X² \+ 1/)
    assert.match(task, /J = \(P²\)/)
    assert.match(task, /√J/)
    await note.fill('Does a list of points remember an exponent?')
    assert.doesNotMatch(await read(page), /I\(S\) = \(P\)|−2i|h\(−i\)/)
    await reveal(page, /^Dot hint 1/)
    assert.doesNotMatch(await read(page), /−2i|h\(−i\)/)
    await reveal(page, /^Dot hint 2/)
    assert.doesNotMatch(await read(page), /I\(S\) = \(P\)|−2i/)
    if (scripts) assert.equal(await page.evaluate(() => window.find('−2i')), false)
    await reveal(page, /^Check the dots/)
    const answer = await read(page)
    for (const step of ['−2i', 'I(S) = (P)', '√J = (P)', 'P ∉ J']) assert.ok(answer.includes(step), step)
    await link(page, /resume my two dots/i)
    assert.ok(await focused(note))
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('enter at a change of field, compare the two tests and return, scripts ' + scripts, async t => {
    const page = await visit(t, '#field', scripts)
    const field = page.getByRole('region', { name: /same ink/i })
    const prompt = await field.innerText()
    for (const input of ['ℝ[X]', 'X² + 1', 'V', '√', 'conjugate', 'minimal polynomial']) {
      assert.ok(prompt.includes(input), input)
    }
    const note = field.getByRole('textbox')
    await note.fill('Does every real test force the other root?')
    assert.doesNotMatch(await read(page), /Vℝ\(B\) = ∅|−2i|prime ideal/)
    await reveal(page, /^Field hint 1/)
    await reveal(page, /^Field hint 2/)
    assert.doesNotMatch(await read(page), /Vℝ\(B\) = ∅|Iℝ\(∅\) = ℝ/)
    await reveal(page, /^Compare the fields/)
    const answer = await field.innerText()
    for (const step of ['Vℝ(B) = ∅', 'Iℝ(∅) = ℝ[X]', '√B = B', '−2i', 'minimal polynomial', 'conjugation']) {
      assert.ok(answer.includes(step), step)
    }
    await link(page, /back to the drawing/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my two dots/i })))
    assert.equal(await note.inputValue(), 'Does every real test force the other root?')
    assert.ok(await fits(page))
  })
}

test('skip the introduction and read the finite and arbitrary cases separately', async t => {
  const page = await visit(t, '#dots', true)
  await page.getByRole('radio', { name: /know ideals/i }).press('Space')
  assert.doesNotMatch(await read(page), /successful entries/)
  assert.match(await read(page), /all common zeros/)
  await link(page, /arbitrary finite sets/i)
  await reveal(page, /^Read the argument/)
  const text = await read(page)
  for (const step of ['V(I(S)) = S', 'Xⱼ − aⱼ', '√J ⊆ I(V(J))', 'algebraically closed', 'I(V(J)) ⊆ √J']) {
    assert.ok(text.includes(step), step)
  }
  assert.match(text, /quote/i)
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('visit a field lesson and the certificate by keyboard, scripts ' + scripts, async t => {
    const page = await visit(t, '#field', scripts)
    const note = page.getByRole('textbox', { name: /two coefficient tests/i })
    await note.fill('What changes if i must stay fixed?')
    await reveal(page, /^Field hint 1/)
    await reveal(page, /^Compare the fields/)
    await reveal(page, /^Evidence/)
    for (const [name, content] of [[/fixing i/i, /ink on i/], [/Lean source/i, /theorem orbit/]]) {
      const target = page.getByRole('link', { name })
      assert.equal(await target.getAttribute('target'), '_blank')
      assert.equal(await target.getAttribute('rel'), 'noopener')
      const popup = page.waitForEvent('popup')
      await target.press('Enter')
      const guest = await popup
      await guest.waitForLoadState()
      assert.match(await guest.locator('body').innerText(), content)
      await guest.close()
      await link(page, /resume the field question/i)
      assert.ok(await focused(note))
      assert.equal(await note.inputValue(), 'What changes if i must stay fixed?')
      assert.match(await read(page), /How small/)
      assert.ok(await fits(page))
    }
  })
}
