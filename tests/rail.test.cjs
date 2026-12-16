const { test } = require('node:test')
const assert = require('node:assert/strict')
const { pathToFileURL } = require('node:url')
const { readFile } = require('node:fs/promises')
const { chromium } = require('playwright')

async function entry(t, anchor, javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ offline: true, javaScriptEnabled,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/rail.html').href + '#' + anchor)
  return page
}

const follow = (p, name) => p.getByRole('link', { name }).press('Enter')
const open = (p, name) => p.getByText(name).press('Enter')
const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('a cold start on the rail, with a choice still to make after the first hint', async t => {
  const p = await entry(t, 'rail')
  const rail = p.getByRole('region', { name: /rail/i })
  assert.match(await rail.innerText(), /5, 0.*2t, t.*closest.*every/is)
  const note = rail.getByRole('textbox')
  await note.fill('Halfway along?')
  assert.equal(await p.evaluate(() => window.find('(4, 2)')), false)
  await open(rail, /^Rail hint 1/)
  assert.doesNotMatch(await rail.innerText(), /4, 2|t = 2/)
  await open(rail, /^Rail hint 2/)
  await open(rail, /^Check every/)
  assert.match(await rail.innerText(), /5.*t − 2.*(positive|zero).*4, 2/is)
  assert.match(await rail.getByRole('img').getAttribute('aria-label'), /rail.*4, 2.*target/i)
  await follow(rail, /resume my estimate/i)
  assert.equal(await note.inputValue(), 'Halfway along?')
  assert.ok(await note.evaluate(n => n === document.activeElement))
  await fits(p)
})

for (const scripts of [true, false]) {
  test('derive the line criterion without opening the real example, scripts ' + scripts, async t => {
    const p = await entry(t, 'line', scripts)
    await p.getByRole('radio', { name: /know inner products/i }).check()
    const line = p.getByRole('region', {name: /any line/i})
    assert.match(await line.innerText(), /ℝ.*ℂ.*nonzero.*first.*every.*exactly/is)
    await open(line, /^Line hint 1/)
    assert.doesNotMatch(await line.innerText(), /⟨x, u⟩ \/|Pythagoras/)
    await open(line, /^Line hint 2/)
    await open(line, /^Find the coefficient/)
    assert.match(await line.innerText(), /⟨x, u⟩ \/ ⟨u, u⟩.*conjugate.*multiple/is)
    assert.doesNotMatch(await line.innerText(), /Pythagoras/)
    await open(line, /^Compare all/)
    assert.match(await line.innerText(), /Pythagoras.*‖x − p‖².*positive.*closest.*other/is)
    await fits(p)
  })
}

test('use the clock direction with a new probe, then return to the same question', async t => {
  const p = await entry(t, 'phase', false)
  const phase = p.getByRole('region', {name: /complex/i})
  assert.match(await phase.innerText(), /ℂ².*1, i.*0, 2.*conjugate.*closest/is)
  const note = phase.getByRole('textbox')
  await note.fill('Does i belong on the left?')
  const [clock] = await Promise.all([p.waitForEvent('popup'), follow(phase, /clock hand/i)])
  await clock.waitForLoadState()
  assert.match(clock.url(), /quarter-turn.html#clock$/)
  await clock.close()
  await follow(phase, /resume my complex/i)
  assert.equal(await note.inputValue(), 'Does i belong on the left?')
  await open(phase, /^Complex hint 1/)
  assert.doesNotMatch(await phase.innerText(), /−4i/)
  await open(phase, /^Complex hint 2/)
  await open(phase, /^Settle/)
  assert.match(await phase.innerText(), /−2i.*−i, 1.*−4i/is)
  await fits(p)
})

test('start directly at Roman 6.14, for every subspace admitting the projection', async t => {
  const p = await entry(t, 'adjoint')
  const task = p.getByRole('region', {name: /6\.14/})
  assert.match(await task.innerText(), /linear.*P.*subspace.*residual.*adjoint.*⟨Px, y⟩/is)
  assert.doesNotMatch(await task.innerText(), /⟨Px, Py⟩/)
  await open(task, /^Adjoint hint 1/)
  assert.doesNotMatch(await task.innerText(), /⟨Px, Py⟩/)
  await open(task, /^Adjoint hint 2/)
  await open(task, /^Move the projection/)
  assert.match(await task.innerText(), /y − Py.*⟨Px, Py⟩.*x − Px.*⟨x, Py⟩/is)
  await open(task, /^Return to a line/)
  assert.match(await task.innerText(), /linear.*multiples.*orthogonal/is)
  await fits(p)
})

test('change the measuring rule and return to the original hook', async t => {
  const p = await entry(t, 'meter', false)
  const task = p.getByRole('region', {name: /meter/i})
  assert.match(await task.innerText(), /5, 0.*2t, t.*a − 2b.*B.*minimum.*uniqueness/is)
  await open(task, /^Meter hint 1/)
  await open(task, /^Meter hint 2/)
  await open(task, /^Read the meter/)
  assert.match(await task.innerText(), /bilinear.*zero.*25.*division.*positive/is)
  await open(task, /^Restore ordinary/)
  assert.match(await task.innerText(), /10.*5.*4, 2.*1, −2/is)
  await follow(task, /return to the rail/i)
  assert.match(p.url(), /#rail$/)
  await fits(p)
})

for (const scripts of [true, false]) {
  test('inspect evidence by keyboard and retain the exercise and first hint, scripts ' + scripts, async t => {
    const p = await entry(t, '', scripts)
    await follow(p, /^Exercise 6.14$/)
    const original = p.url()
    assert.match(original, /#adjoint$/)
    const task = p.getByRole('region', {name: /6\.14/})
    const note = task.getByRole('textbox')
    await note.fill('What happens to the residual?')
    await open(task, /^Adjoint hint 1/)
    await open(p, /^Sources and evidence/)
    for (const [name, expected] of [
      ['Theorem 5.39', /Theorem 5\.39/], ['exercise record', /L\.x6\.14/],
      ['projection proof', /proves: lin\.rail\.move/], ['line proof', /proves: lin\.rail\.closest/],
      ['lost uniqueness', /refutes: lin\.rail\.unique/], ['Lean certificate', /theorem closest/],
      ['import checks', /import Arche/], ['proof guide', /M032\/L\.x6\.14/]
    ]) {
      const link = p.getByRole('link', {name, exact: true})
      const [result] = await Promise.all([
        Promise.race([
          p.waitForEvent('popup').then(tab => ({tab})),
          p.waitForEvent('download').then(download => ({download})),
          p.waitForEvent('framenavigated').then(() => assert.fail(name + ' replaced the lesson'))
        ]),
        link.press('Enter')
      ])
      if (result.tab) {
        assert.equal(await result.tab.evaluate(() => window.opener === null), true)
        assert.match(await result.tab.locator('body').innerText(), expected)
        await result.tab.close()
      } else {
        assert.match(await readFile(await result.download.path(), 'utf8'), expected)
      }
      assert.equal(p.url(), original)
      assert.ok(await link.isVisible())
      assert.equal(await note.inputValue(), 'What happens to the residual?')
      assert.match(await task.innerText(), /which of the four vectors/i)
      assert.doesNotMatch(await task.innerText(), /⟨Px, Py⟩/)
    }
    await follow(task, /resume my adjoint proof/i)
    assert.ok(await note.evaluate(el => el === document.activeElement))
    await fits(p)
  })
}

test('take a second projection without mistaking the extra question for 6.14', async t => {
  const page = await entry(t, 'adjoint', false)
  const task = page.getByRole('region', {name: /6\.14/})
  assert.doesNotMatch(await task.innerText(), /P² = P/)
  await open(task, /^After the exercise/)
  assert.match(await task.innerText(), /Px − P\(Px\).*itself.*positive definite.*P² = P.*⟨Px, y⟩/is)
  assert.doesNotMatch(await task.innerText(), /arbitrary operator/i)
  await fits(page)
})
