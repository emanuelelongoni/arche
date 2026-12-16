const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.context().setOffline(true)
  await page.goto(pathToFileURL('library/study/yoneda.html').href + fragment)
  assert.equal(await page.evaluate(() => matchMedia('(scripting: enabled)').matches), javaScriptEnabled)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

for (const scripts of [true, false]) {
  test('add an unused colour and reconstruct both paths of the missing square, scripts ' + scripts, async t => {
    const page = await open(t, '', scripts)
    const note = page.getByRole('textbox', { name: /my palette/i })
    await note.fill('Adding a colour should change nothing.')
    assert.match(await read(page), /every colour/i)
    await reveal(page, /^Palette hint 1/)
    assert.doesNotMatch(await read(page), /bottom gives/i)
    if (scripts) assert.equal(await page.evaluate(() => window.find('bottom gives')), false)
    await reveal(page, /^Palette hint 2/)
    assert.doesNotMatch(await read(page), /bottom gives/i)
    await reveal(page, /^Check the palette/)
    await page.getByRole('img', { name: /postcompose.*choose/i }).waitFor()
    const text = await read(page)
    assert.match(text, /top gives blue/i)
    assert.match(text, /bottom gives red/i)
    await link(page, /revisit my palette/i)
    assert.ok(await focused(note))
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('enter at the arbitrary functor and compare the two inverse calculations, scripts ' + scripts, async t => {
    const page = await open(t, '#one', scripts)
    const note = page.getByRole('textbox', { name: /my one input/i })
    await note.fill('Does the answer have to be an arrow?')
    assert.match(await read(page), /locally small/)
    await reveal(page, /^Input hint 1/)
    await reveal(page, /^Input hint 2/)
    assert.doesNotMatch(await read(page), /F\(g\)\(e\)/)
    await reveal(page, /^Recover the family/)
    const text = (await read(page)).replace(/\s+/g, ' ')
    assert.match(text, /F\(j ∘ g\)\(e\) = F\(j\)\(F\(g\)\(e\)\)/)
    assert.match(text, /E\(T\(e\)\) = F\(idA\)\(e\) = e/)
    assert.match(text, /T\(E\(α\)\) = α/)
    assert.match(text, /g ∘ f/)
    await link(page, /revisit my input/i)
    assert.ok(await focused(note))
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('start with representation and test necessity as well as sufficiency, scripts ' + scripts, async t => {
    const page = await open(t, '#represent', scripts)
    const note = page.getByRole('textbox', { name: /my representing/i })
    await note.fill('What about the empty set?')
    assert.match(await read(page), /all sets S/)
    await reveal(page, /^Representation hint 1/)
    await reveal(page, /^Representation hint 2/)
    assert.doesNotMatch(await read(page), /b = a/)
    await reveal(page, /^Check the representation/)
    const text = await read(page)
    assert.match(text, /singleton/)
    assert.match(text, /b = a/)
    assert.match(text, /empty set/)
    assert.match(text, /constant/)
    await link(page, /revisit my representing/i)
    assert.ok(await focused(note))
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('enter at the repair and return to the original decision, scripts ' + scripts, async t => {
    const page = await open(t, '#return', scripts)
    const note = page.getByRole('textbox', { name: /my repairs/i })
    await note.fill('Does it have to be a tile?')
    assert.match(await read(page), /all possible rules/)
    await reveal(page, /^Return hint 1/)
    await reveal(page, /^Return hint 2/)
    assert.doesNotMatch(await read(page), /exactly two/i)
    await reveal(page, /^Classify the rules/)
    assert.match(await read(page), /exactly two/i)
    assert.match(await read(page), /stay red/i)
    await link(page, /return to my palette/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my palette/i })))
    assert.equal(await note.inputValue(), 'Does it have to be a tile?')
    assert.ok(await fits(page))
  })
}

test('skip the introduction, visit the lamp and inspect the actual Lean proof by keyboard', async t => {
  const page = await open(t, '#one', true)
  await page.getByRole('radio', { name: /know functors/i }).press('Space')
  assert.doesNotMatch(await read(page), /The inputs travel/)
  assert.match(await read(page), /postcomposition/)
  const note = page.getByRole('textbox', { name: /my one input/i })
  await note.fill('Does changing g change the chosen element?')
  for (const [label, expected, resume] of [
    [/marked lamp/i, /starting light/i, /resume my question/i],
    [/Lean source/i, /theorem buildRead/, /back to my input/i],
  ]) {
    if (expected.source.startsWith('theorem')) {
      await reveal(page, /^Recover the family/)
      await reveal(page, /^Inspect the evidence/)
    }
    const target = page.getByRole('link', { name: label })
    assert.equal(await target.getAttribute('target'), '_blank')
    assert.equal(await target.getAttribute('rel'), 'noopener')
    const popup = page.waitForEvent('popup')
    await target.press('Enter')
    const guest = await popup
    await guest.waitForLoadState()
    assert.match(await guest.locator('body').innerText(), expected)
    await guest.close()
    await link(page, resume)
    assert.ok(await focused(note))
    assert.equal(await note.inputValue(), 'Does changing g change the chosen element?')
  }
  assert.match(await read(page), /T\(E\(α\)\) = α/)
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('try the printed question before the extension and preserve the original attempt, scripts ' + scripts, async t => {
    const page = await open(t, '#point', scripts)
    const field = page.getByRole('textbox', { name: /my first domain/i })
    await field.fill('I can encode by constant functions.')
    await reveal(page, /^Domain hint 1/)
    await reveal(page, /^Domain hint 2/)
    await reveal(page, /^Check one domain/)
    assert.match(await read(page), /g\(a\)/)
    assert.doesNotMatch(await read(page), /b = a/)
    await link(page, /try every domain/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my representing/i })))
    assert.equal(await field.inputValue(), 'I can encode by constant functions.')
    assert.ok(await fits(page))
  })
}
