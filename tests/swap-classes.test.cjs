const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 720 } })
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  page.setDefaultTimeout(2500)
  await page.context().setOffline(true)
  await page.goto(pathToFileURL('library/study/swap-classes.html').href + fragment)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

test('group six slips before choosing a proof', async t => {
  const page = await open(t, '')
  const plan = page.getByRole('textbox', { name: /my piles/i })
  await plan.fill('Do I have to order the names in a swap?')
  assert.match(await read(page), /g t g⁻¹/)
  await reveal(page, /^First hint.*slips/)
  assert.equal(await page.evaluate(() => window.find('vt =')), false)
  await reveal(page, /^Second hint.*slips/)
  assert.doesNotMatch(await read(page), /6 = 1|6 ÷ 2/)
  await reveal(page, /^Sort the slips/)
  const text = await read(page)
  assert.match(text, /g\(1\)/)
  assert.match(text, /g\(2\)/)
  assert.match(text, /three piles/i)
  await link(page, /revisit.*piles/i)
  assert.ok(await focused(plan))
  assert.ok(await fits(page))
})

test('use just the coset argument, then compare the two maps', async t => {
  const page = await open(t, '#count')
  const note = page.getByRole('textbox', { name: /my two/i })
  await note.fill('Does the order of the conjugators matter?')
  await reveal(page, /^First hint.*count/)
  await reveal(page, /^Second hint.*count/)
  await reveal(page, /^Count by cosets/)
  assert.match(await read(page), /g⁻¹h/)
  assert.match(await read(page), /6 ÷ 2 = 3/)
  assert.doesNotMatch(await read(page), /orbit–stabiliser gives/i)
  await reveal(page, /^Compare the maps/)
  assert.match(await read(page), /gC ↦ gtg⁻¹/)
  assert.ok(await fits(page))
})

test('visit the orbit problem or skip it and count by stabilisers', async t => {
  const page = await open(t, '#count')
  const note = page.getByRole('textbox', { name: /my two/i })
  await note.fill('Who fixes the instruction?')
  const popup = page.waitForEvent('popup')
  await link(page, /visit orbit/i)
  const guest = await popup
  await guest.getByRole('heading', { name: /gets there/i }).waitFor()
  await guest.close()
  await link(page, /resume my count/i)
  assert.ok(await focused(note))
  await page.getByRole('radio', { name: /know.*orbit/i }).press('Space')
  assert.doesNotMatch(await read(page), /visit orbit/i)
  await reveal(page, /^Count by stabilisers/)
  assert.match(await read(page), /orbit–stabiliser gives/i)
  assert.match(await read(page), /6 ÷ 2 = 3/)
  assert.doesNotMatch(await read(page), /g⁻¹h/)
  assert.equal(await note.inputValue(), 'Who fixes the instruction?')
  assert.ok(await fits(page))
})


for (const scripts of [true, false]) {
  test('restrict the printer without changing its inputs, scripts ' + scripts, async t => {
    const page = await open(t, '#pin', scripts)
    const note = page.getByRole('textbox', { name: /my allowed/i })
    await note.fill('Does t itself have to be allowed?')
    await reveal(page, /^First hint.*pin/)
    await reveal(page, /^Second hint.*pin/)
    assert.doesNotMatch(await read(page), /H ∩ C|v ∉/)
    await reveal(page, /^Check the pin/)
    const text = await read(page)
    assert.match(text, /H ∩ C = \{e\}/)
    assert.match(text, /\{t, u\}/)
    assert.match(text, /t ∉ H/)
    await link(page, /revisit.*allowed/i)
    assert.ok(await focused(note))
    assert.ok(await fits(page))
  })
}


for (const scripts of [true, false]) {
  test('check Example 1.10 and return to the slips, scripts ' + scripts, async t => {
    const page = await open(t, '#equation', scripts)
    const field = page.getByRole('textbox', { name: /my classes/i })
    const note = 'I think each printed answer contributes one term.'
    await field.fill(note)
    await reveal(page, /^First hint.*equation/)
    await reveal(page, /^Second hint.*equation/)
    assert.doesNotMatch(await read(page), /6 = 1 \+ 2/)
    await reveal(page, /^Check the class equation/)
    const text = await read(page)
    assert.match(text, /6 = 1 \+ 2 \+ 3/)
    assert.match(text, /Z\(G\) = \{e\}/)
    await link(page, /return.*piles/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my piles/i })))
    assert.equal(await field.inputValue(), note)
    assert.ok(await fits(page))
  })
}


test('open the offline proof for these very slips and recover the unfinished count', async t => {
  const page = await open(t, '#count')
  const field = page.getByRole('textbox', { name: /my two/i })
  const note = 'I have a bijection but what did I use?'
  await field.fill(note)
  await reveal(page, /^Count by cosets/)
  await reveal(page, /^Inspect the evidence/)
  const evidence = page.getByRole('link', { name: /Lean source/i })
  assert.equal(await evidence.getAttribute('target'), '_blank')
  assert.equal(await evidence.getAttribute('rel'), 'noopener')
  const popup = page.waitForEvent('popup')
  await evidence.press('Enter')
  const guest = await popup
  await guest.waitForLoadState()
  assert.match(await guest.locator('body').innerText(), /theorem byCosets/)
  await guest.close()
  await link(page, /back to my count/i)
  assert.ok(await focused(field))
  assert.equal(await field.inputValue(), note)
  assert.match(await read(page), /g⁻¹h/)
  assert.ok(await fits(page))
})


test('take the optional printed target and reconstruct the label question directly', async t => {
  const page = await open(t, '#equation')
  await reveal(page, /^Read Aluffi/)
  assert.match(await read(page), /6 = 1 \+ 2 \+ 3/)
  await reveal(page, /^First hint.*printer/)
  await reveal(page, /^Second hint.*printer/)
  assert.doesNotMatch(await read(page), /three piles together/i)
  await reveal(page, /^Check the class equation/)
  assert.match((await read(page)).replace(/\s+/g, ' '), /three piles together/i)
})

test('moving people and moving instructions are separate visits', async t => {
  const page = await open(t, '#pin')
  const note = page.getByRole('textbox', { name: /my allowed/i })
  await note.fill('Seat 1 keeps its name.')
  const popup = page.waitForEvent('popup')
  await link(page, /try the seats/i)
  const guest = await popup
  await guest.getByRole('heading', { name: /three seats/i }).waitFor()
  await guest.close()
  assert.equal(await note.inputValue(), 'Seat 1 keeps its name.')
  assert.doesNotMatch(await read(page), /H ∩ C/)
})

