const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, fragment, scripts = true, width = 320) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({
    offline: true, javaScriptEnabled: scripts, viewport: { width, height: 740 },
  })
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  page.setDefaultTimeout(2000)
  await page.goto(pathToFileURL('library/study/loops.html').href + fragment)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const link = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = page => page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)
const focused = field => field.evaluate(node => node === document.activeElement)

test('try the wedge and return from word choices to both inclusion maps', async t => {
  const page = await open(t, '')
  const notes = page.getByRole('textbox', { name: /my wedge/i })
  assert.match(await read(page), /0, 0/)
  assert.match(await read(page), /increasing lap of the left/i)
  assert.match(await read(page), /reverse.*subtract/i)
  await notes.fill('Do the short tails matter?')
  const other = page.waitForEvent('popup')
  await link(page, /visit.*words/i)
  const words = await other
  await words.getByRole('heading', { name: /mirror/i }).waitFor()
  await words.close()
  await link(page, /resume my wedge/i)
  assert.ok(await focused(notes))
  assert.equal(await notes.inputValue(), 'Do the short tails matter?')
  await reveal(page, /^First hint.*wedge/i)
  await reveal(page, /^Second hint.*wedge/i)
  assert.doesNotMatch(await read(page), /ℤ ∗ ℤ/)
  await reveal(page, /^Walk.*wedge/i)
  const answer = await read(page)
  for (const result of [/open/, /path connected/, /ℤ ∗ ℤ/, /e ↦ 0/g, /unique/]) {
    assert.match(answer, result)
  }
  assert.ok(await fits(page))
})

for (const scripts of [true, false]) {
  test('enter directly by the bands and test the scores, scripts ' + scripts, async t => {
    const page = await open(t, '#bands', scripts)
    const bands = page.getByRole('region', { name: /cylinder/i })
    const notes = bands.getByRole('textbox')
    await notes.fill('I want to count two laps')
    await link(page, /pointed gluing theorem/)
    await reveal(page, /What may I quote/)
    assert.match(await read(page), /fi = gj/)
    await link(page, /back to the cylinder calculation/i)
    assert.ok(await focused(notes))
    assert.match(await bands.innerText(), /−1/)
    assert.match(await bands.innerText(), /winding/)
    await reveal(page, /^First hint.*bands/i)
    await reveal(page, /^Second hint.*bands/i)
    assert.doesNotMatch(await read(page), /1 ≠ 0/)
    await reveal(page, /^Compute.*bands/i)
    const solution = await bands.innerText()
    assert.match(solution, /n ↦ n/)
    assert.match(solution, /1 ≠ 0/)
    assert.match(solution, /unique/)
    assert.doesNotMatch(await read(page), /sceptic's deformation/)
    await link(page, /return to the station/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my wedge/i })))
    await link(page, /resume the bands/i)
    assert.ok(await focused(notes))
    assert.ok(await fits(page))
  })
}

test('skip loop reminders and attempt the two cuts from the disconnected overlap', async t => {
  const page = await open(t, '#cuts')
  const cuts = page.getByRole('region', { name: /cuts/i })
  assert.match(await cuts.innerText(), /−1/)
  await cuts.getByRole('textbox').fill('Can a change of basepoint work?')
  await page.getByRole('radio', { name: /I know/ }).press('Space')
  assert.doesNotMatch(await read(page), /Loop reminder/)
  assert.equal(await page.evaluate(() => window.find('winding 1')), false)
  await reveal(page, /^First hint.*cuts/i)
  await reveal(page, /^Second hint.*cuts/i)
  assert.doesNotMatch(await cuts.innerText(), /winding 1/)
  await reveal(page, /^Meet.*cuts/i)
  const solution = await cuts.innerText()
  assert.match(solution, /intermediate value/i)
  assert.match(solution, /groupoid/)
  assert.match(solution, /winding 1/)
  assert.ok(await fits(page))
})

test('inspect the cited input, three arguments and the proof replay offline', async t => {
  const page = await open(t, '#cuts', false)
  await reveal(page, /^Inspect.*evidence/i)
  assert.match(await read(page), /PointedVanKampen/)
  for (const [label, expected] of [
    ['Source map', /B\.p138-141\.pointed/],
    ['Wedge argument', /Arche\.Loops\.wedge/],
    ['Four maps', /Arche\.Loops\.bandMaps/],
    ['Disconnected witness', /Arche\.Loops\.fails/],
    ['Half turns', /Arche\.Loops\.journey/],
    ['Lean source', /theorem identify/],
    ['Import checks', /#print axioms Arche.LoopChecks.noUniqueness/],
    ['Proof guide', /M078.q08/],
  ]) {
    const next = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(download => ({ download })),
    ])
    await link(page, label)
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
  assert.doesNotMatch(await read(page), /sceptic's deformation/)
  assert.ok(await fits(page))
})

for (const width of [320, 1024]) {
  test('enter at the cuts without a prior wedge attempt at ' + width + 'px', async t => {
    const page = await open(t, '#cuts', true, width)
    const cuts = page.getByRole('region', { name: /cuts/i })
    await reveal(page, /^Meet.*cuts/i)
    const solution = await cuts.innerText()
    assert.doesNotMatch(solution, /tails|revisit|shrink both coordinates/i)
    assert.match(solution, /connected.*zero/is)
    assert.match(solution, /path.*intermediate value|intermediate value.*path/is)
    assert.doesNotMatch(await read(page), /ℤ ∗ ℤ|sceptic's deformation|two identity legs/)
    assert.doesNotMatch(solution, /pushout of groupoids/i)
    await reveal(page, /^Optional.*groupoid theorem/i)
    assert.match(await cuts.innerText(), /pushout of groupoids/i)
    assert.match(await cuts.innerText(), /extends uniquely/i)
    await link(cuts, /wedge/i)
    assert.ok(await focused(page.getByRole('textbox', { name: /my wedge/i })))
    assert.ok(await fits(page))
  })
}
