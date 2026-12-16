const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment, scripts = true, width = 320) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({
    offline: true, javaScriptEnabled: scripts, viewport: { width, height: 760 },
  })
  context.on('request', req => assert.equal(new URL(req.url()).protocol, 'file:'))
  const page = await context.newPage()
  page.setDefaultTimeout(2500)
  await page.goto(pathToFileURL('library/study/interchange.html').href + fragment)
  return page
}

const read = region => region.innerText()
const reveal = (region, name) => region.getByText(name).press('Enter')
const link = (region, name) => region.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

test('read a square in either order and compare the two diagonals', async t => {
  const page = await open(t, '#tiles')
  const square = page.getByRole('region', { name: /blank/i })
  const note = square.getByRole('textbox')
  assert.match(await read(square), /H\(a, b\)/)
  assert.match(await read(square), /V\(a, c\)/)
  assert.doesNotMatch(await read(square), /V\(y, x\)/)
  await note.fill('Does putting both in one row help?')
  await reveal(square, /^First hint/)
  // There need not be any tiles except the unit.
  assert.doesNotMatch(await read(square), /non[- ]?blank/i)
  assert.doesNotMatch(await read(square), /V\(y, x\)/)
  await reveal(square, /^Second hint/)
  assert.doesNotMatch(await read(square), /V\(y, x\)/)
  await reveal(square, /^Read both/)
  assert.match(await read(square), /H\(x, y\) = V\(x, y\)/)
  assert.match(await read(square), /V\(y, x\)/)
  assert.match(await read(square), /H\(y, x\)/)
  await link(square, /resume/i)
  assert.ok(await focused(note))
  assert.ok(await fits(page))
})

test('drop only interchange and keep a counterexample after a visit to groups', async t => {
  const page = await open(t, '#switches', false)
  const switches = page.getByRole('region', { name: /switch/i })
  const note = switches.getByRole('textbox')
  assert.match(await read(switches), /rightmost first/)
  assert.match(await read(switches), /H\(p, q\)/)
  await note.fill('Test 0')
  const visit = page.waitForEvent('popup')
  await link(switches, /groups/i)
  const groups = await visit
  await groups.getByRole('heading', { name: /instruction/i }).waitFor()
  await groups.close()
  await link(switches, /resume/i)
  assert.ok(await focused(note))
  assert.equal(await note.inputValue(), 'Test 0')
  await reveal(switches, /^First hint/)
  await reveal(switches, /^Second hint/)
  assert.doesNotMatch(await read(switches), /0 → 0 → 1/)
  await reveal(switches, /^Test the switches/)
  assert.match(await read(switches), /0 → 0 → 1/)
  assert.match(await read(switches), /0 → 1 → 2/)
  assert.doesNotMatch(await page.getByRole('main').innerText(), /V\(y, x\)/)
  assert.ok(await fits(page))
})

for (const [width, scripts] of [[320, true], [1024, false]]) {
  test('enter Exercise 6.4 and prove descent with or without a detour, width ' + width, async t => {
    const page = await open(t, '#loops', scripts, width)
    const loops = page.getByRole('region', { name: /exercise 6.4/i })
    const note = loops.getByRole('textbox')
    assert.match(await read(loops), /Eckmann–Hilton/)
    assert.match(await read(loops), /n ≥ 2/)
    assert.match(await read(loops), /basepoint/)
    assert.doesNotMatch(await read(loops), /transpose|interchange/i)
    await note.fill('Does a blank really do nothing?')
    if (scripts) {
      await loops.getByRole('radio', { name: /I know/ }).press('Space')
      assert.doesNotMatch(await read(loops), /loop reminder/i)
      assert.equal(await page.evaluate(() => window.find('transpose')), false)
      await reveal(loops, /^First hint/)
      assert.doesNotMatch(await read(loops), /transpose/)
      await reveal(loops, /^Second hint/)
      await link(loops, /try the tiles/i)
      assert.ok(await focused(page.getByRole('textbox', { name: /two readings/i })))
      await link(page, /resume exercise/i)
      assert.ok(await focused(note))
    }
    await reveal(loops, /^Work through/)
    const result = await read(loops)
    // The family criterion needs continuity of the reindexing at both stages.
    for (const swap of [/\(s,\s*t\)\s*↦\s*\(t,\s*s\)/, /\(u,\s*s,\s*t\)\s*↦\s*\(u,\s*t,\s*s\)/]) {
      const argument = loops.getByRole('paragraph').filter({ hasText: swap })
      assert.match(await read(argument), /continuous.*projection|projection.*continuous/i)
    }
    for (const step of [/compact-open/, /transpose/, /homotop/i, /quadrant/,
      /unit/, /rightmost first/, /Theorem 6.4/, /Corollary 6.4.1/, /H\(x, y\) = V\(x, y\)/]) {
      assert.match(result, step)
    }
    assert.equal(await note.inputValue(), 'Does a blank really do nothing?')
    assert.ok(await fits(page))
  })
}

test('open source and proof evidence by keyboard and recover the unfinished proof', async t => {
  const page = await open(t, '#loops', false)
  const note = page.getByRole('textbox', { name: /my proof/i })
  await note.fill('Does the transpose respect both endpoints?')
  await reveal(page, /^Inspect the evidence/)
  for (const [label, expected] of [
    ['Source record', /B\.x6\.4/],
    ['Proof guide', /M065\/B\.x6\.1/],
    ['Lean source', /theorem quadrants/],
    ['Public import', /#print axioms sphere/],
    ['Two fillings', /Arche\.Interchange\.diagonals/],
    ['Descent proof', /Arche\.Interchange\.descend/],
    ['Common unit', /Arche\.Interchange\.units/],
    ['Four quadrants', /Arche\.Interchange\.onClasses/],
    ['Sphere transfer', /Arche\.Interchange\.sphere/],
    ['Failed law', /Arche\.Interchange\.switches/],
  ]) {
    const evidence = page.getByRole('link', { name: label, exact: true })
    assert.equal(await evidence.getAttribute('target'), '_blank')
    assert.match(await evidence.getAttribute('rel'), /\bnoopener\b/)
    const next = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(download => ({ download })),
    ])
    await evidence.press('Enter')
    const { tab, download } = await next
    if (tab) {
      assert.match(await tab.locator('body').innerText(), expected)
      await tab.close()
    } else {
      let body = ''
      for await (const chunk of await download.createReadStream()) body += chunk
      assert.match(body, expected)
    }
  }
  await link(page, /resume exercise/i)
  assert.ok(await focused(note))
  assert.equal(await note.inputValue(), 'Does the transpose respect both endpoints?')
  assert.ok(await fits(page))
})
