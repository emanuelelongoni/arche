const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function enter(t, fragment, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 640 } })
  await page.context().setOffline(true)
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(3000)
  await page.goto(pathToFileURL('library/study/receipts.html').href + fragment)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

async function startDesk(page, route) {
  const section = page.locator(route)
  assert.equal(await section.getByRole('link', { name: /resume my desk notes/i }).count(), 0)
  const start = section.getByRole('link', { name: /two-desk question/i })
  assert.equal(await start.count(), 1)
  await start.press('Enter')
  assert.equal(new URL(page.url()).hash, '#desk')
  assert.ok(await focused(page.locator('#desk')))
  const prompt = await page.getByText(/^A form visits desk/).boundingBox()
  assert.ok(prompt.y >= 0 && prompt.y + prompt.height <= page.viewportSize().height)
}

for (const scripts of [true, false]) {
  test('try a negative receipt before seeing the implication table, scripts ' + scripts, async t => {
    const page = await enter(t, '#desk', scripts)
    const note = page.getByRole('textbox', { name: /my receipts/i })
    await note.fill('Keep the negative receipt at the first desk only?')
    assert.match(await read(page), /every ordered pair/i)
    assert.doesNotMatch(await read(page), /all nine/i)
    for (const hint of [/^Desk hint 1/, /^Desk hint 2/]) {
      await reveal(page, hint)
      assert.doesNotMatch(await read(page), /¬P = ∅/)
      assert.equal(await page.getByRole('table').count(), 0)
    }
    if (scripts) assert.equal(await page.evaluate(() => window.find('¬P = ∅')), false)
    await reveal(page, /^Compare the receipts/)
    const table = page.getByRole('table', { name: /implication/i })
    assert.deepEqual(await table.getByRole('cell').allInnerTexts(),
      ['T', 'T', 'T', '∅', 'T', 'T', '∅', 'P', 'T'])
    const text = await read(page)
    assert.match(text, /¬P = ∅/)
    assert.match(text, /P ∪ ¬P = P/)
    assert.match(text, /\{0\}/)
    await link(page, /resume my receipts/i)
    assert.ok(await focused(note))
    assert.ok(await fits(page))
  })
}

test('use the direct entrance and recover the subobjects by two probes', async t => {
  const page = await enter(t, '', true)
  assert.match(await read(page), /Start with membership/)
  assert.match(await read(page), /reason classically/)
  await page.getByRole('radio', { name: /know upsets/i }).press('Space')
  assert.doesNotMatch(await read(page), /Start with membership/)
  assert.match(await read(page), /reason classically/)
  assert.match(await read(page), /upsets ordered by inclusion/)
  await link(page, /arrow category/i)
  await reveal(page, /^Read the subobject/)
  const text = await read(page)
  assert.match(text, /∅ → 1/)
  assert.match(text, /1 → 1/)
  assert.match(text, /Sub\(I\)/)
  assert.match(text, /right inverse/)
  assert.match(text, /natural numbers object/)
  assert.match(text, /T ∖ P/)
  assert.match(text, /P ∪ ¬P/)
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('enter at a fork, reject a false repair and return, scripts ' + scripts, async t => {
    const page = await enter(t, '#fork', scripts)
    const field = page.getByRole('textbox', { name: /my fork/i })
    await field.fill('If both outcomes have receipts is that enough?')
    assert.match(await read(page), /each.*successor/i)
    await reveal(page, /^Fork hint 1/)
    await reveal(page, /^Fork hint 2/)
    assert.doesNotMatch(await read(page), /¬A = \{r\}|¬P = ∅/)
    await reveal(page, /^Check the fork/)
    const text = await read(page)
    assert.match(text, /¬A = \{r\}/)
    assert.match(text, /¬¬A = \{s\}/)
    assert.match(text, /\{s, r\}/)
    assert.doesNotMatch(text, /¬P = ∅/)
    assert.doesNotMatch(await page.locator('#fork').innerText(), /desk again|revisit my first answer/i)
    await startDesk(page, '#fork')
    assert.equal(await field.inputValue(), 'If both outcomes have receipts is that enough?')
    assert.ok(await fits(page))
  })
}

for (const scripts of [true, false]) {
  test('enter the arrow argument with the Set assumption and both proofs, scripts ' + scripts, async t => {
    const page = await enter(t, '#arrows', scripts)
    const section = page.locator('#arrows')
    assert.match(await section.innerText(), /Sub\(D\).*image.*inclusion/s)
    await reveal(page, /^Read the subobject/)
    assert.match(await section.innerText(), /P itself lies below both X and P/)
    assert.match(await section.innerText(), /P ⇒ ∅ = ∅/)
    assert.ok(await fits(page))
    await startDesk(page, '#arrows')
  })

  test('return to an attempted desk from either solution, scripts ' + scripts, async t => {
    const page = await enter(t, '#desk', scripts)
    const note = page.getByRole('textbox', { name: /my receipts/i })
    for (const [route, destination, summary] of [
      ['#arrows', /arrow category/i, /^Read the subobject/],
      ['#fork', /try the fork/i, /^Check the fork/]
    ]) {
      await note.fill('Keep just the first desk?')
      await link(page, destination)
      await reveal(page, summary)
      const resume = page.locator(route).getByRole('link', { name: /resume my desk notes/i })
      assert.equal(await resume.count(), 1)
      await resume.press('Enter')
      assert.equal(new URL(page.url()).hash, '#draft')
      assert.ok(await focused(note))
      assert.equal(await note.inputValue(), 'Keep just the first desk?')
      await note.fill('')
      assert.equal(await resume.count(), 0)
      assert.ok(await fits(page))
    }
  })

  test('visit topology and proof by keyboard without losing the desk attempt, scripts ' + scripts, async t => {
    const page = await enter(t, '#desk', scripts)
    const note = page.getByRole('textbox', { name: /my receipts/i })
    await note.fill('Does the other key change the open singleton?')
    await reveal(page, /^Compare the receipts/)
    await reveal(page, /^Inspect the evidence/)
    for (const [label, expected] of [
      [/survey key/i, /Sierpiński/],
      [/four subsets/i, /theorem fourSets/],
      [/Lean source/i, /theorem excludedDirect/]
    ]) {
      const target = page.getByRole('link', { name: label })
      assert.equal(await target.getAttribute('target'), '_blank')
      assert.equal(await target.getAttribute('rel'), 'noopener')
      const popup = page.waitForEvent('popup')
      await target.press('Enter')
      const guest = await popup
      await guest.waitForLoadState()
      assert.match(await guest.locator('body').innerText(), expected)
      await guest.close()
      await link(page, /resume my receipts/i)
      assert.ok(await focused(note))
      assert.equal(await note.inputValue(), 'Does the other key change the open singleton?')
      assert.match(await read(page), /P ∪ ¬P = P/)
    }
    assert.ok(await fits(page))
  })
}
