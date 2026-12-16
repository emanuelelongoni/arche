const assert = require('node:assert/strict')
const { execFileSync } = require('node:child_process')
const { readFile } = require('node:fs/promises')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

const url = pathToFileURL('build/study/product-return.html')

async function open(t, start = '', javaScriptEnabled = true) {
  execFileSync('python3', ['tools/product_reading.py'])
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const page = await browser.newPage({ javaScriptEnabled, viewport: { width: 320, height: 740 } })
  page.setDefaultTimeout(2500)
  const errors = []
  page.on('pageerror', error => errors.push(error))
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  t.after(() => assert.deepEqual(errors, []))
  await page.goto(url.href + start)
  return page
}

const read = page => page.getByRole('main').innerText()
const box = (page, name) => page.getByRole('textbox', { name })
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const focused = async item => assert.ok(await item.evaluate(el => document.activeElement === el))

test('exercise 11 stands alone with both method constraints and no solution in search', async t => {
  const page = await open(t)
  const overview = await read(page)
  assert.match(overview, /subgroups/i)
  assert.match(overview, /reminders/i)
  assert.doesNotMatch(overview, /kernel|integer powers/i)
  const question = box(page, /open question/i)
  await question.fill('Which half needs uniqueness?')
  await follow(page, /start.*exercise 11/i)
  const task = await read(page)
  assert.match(task, /every group/i)
  assert.match(task, /q₁ ∘ u = a.*q₂ ∘ u = b/is)
  assert.match(task, /q₂ ∘ u = b.*\bu\b.*\blift\b.*\(a, b\).*θ/is)
  assert.match(task, /injective.*subgroup.*surjective.*ℤ/is)
  assert.match(task, /without.*map from G × H to P/is)
  assert.equal(await question.inputValue(), 'Which half needs uniqueness?')
  for (const clue of ['kernel', 'inclusion', 'parity', 'integer test', 'power maps']) {
    assert.equal(await page.evaluate(term => window.find(term), clue), false, clue)
  }
  await box(page, /exercise 11/i).fill('Can I use a cyclic subgroup?')
  await page.getByText(/hint 1.*uniqueness/i).press('Enter')
  assert.doesNotMatch(await read(page), /kernel|inclusion/i)
  await page.getByText(/hint 2.*entries/i).press('Enter')
  assert.doesNotMatch(await read(page), /inclusion/i)
  await page.getByText(/compare.*exercise/i).press('Enter')
  assert.match(await read(page), /kernel.*inclusion.*surjectivity/is)
  await fits(page)
})

test('the set reader can pair, try the global element and go back to the exact dial attempt', async t => {
  const page = await open(t)
  const question = box(page, /open question/i)
  await question.fill('Can different stops give me the same readings?')
  await follow(page, /start.*sets/i)
  const guess = box(page, /prediction/i)
  await guess.fill('East')
  await page.getByText(/check the dial/i).press('Enter')
  assert.match(await read(page), /East is the only/i)
  const wiring = box(page, /diagnosis/i)
  await wiring.fill('The two columns agree.')
  await page.getByRole('radio', { name: /know composition/i }).press('Space')
  assert.doesNotMatch(await read(page), /list of cues/i)
  await page.getByRole('img', { name: /S.*P.*X.*Y/ }).waitFor()
  assert.match(await read(page), /p₁ ∘ u = a.*p₂ ∘ u = b/is)
  await fits(page)
  await follow(page, /try one point/i)
  assert.match(await read(page), /global element/i)
  assert.equal(await page.evaluate(() => window.find('integers')), false)
  assert.equal(await page.evaluate(() => window.find('East is the only')), false)
  await page.getByRole('img', { name: /1.*P.*X.*Y/ }).waitFor()
  await guess.fill('Does the source restrict the first reading?')
  await page.getByText(/try the desk/i).press('Enter')
  assert.match(await page.getByRole('status', { name: /desk/i }).innerText(), /missed request/i)
  await page.getByRole('checkbox', { name: /left/i }).press('Space')
  assert.match(await page.getByRole('status', { name: /desk/i }).innerText(), /one code/i)
  await follow(page, /return.*wiring/i)
  await focused(wiring)
  assert.equal(await question.inputValue(), 'Can different stops give me the same readings?')
  assert.equal(await guess.inputValue(), 'East')
  assert.equal(await wiring.inputValue(), 'The two columns agree.')
  await follow(page, /try one point/i)
  assert.equal(await guess.inputValue(), 'Does the source restrict the first reading?')
  assert.match(await page.getByRole('status', { name: /desk/i }).innerText(), /one code/i)
  await fits(page)
})

test('leave the restricted proof, compare both repairs, practise, and return without opening its answer', async t => {
  const page = await open(t, '#groups')
  const question = box(page, /open question/i)
  const task = box(page, /exercise 11/i)
  const original = 'Would a smaller source work?'
  await question.fill(original)
  await task.fill('I need two arguments here.')
  await follow(page, /visit the desk/i)
  assert.equal(await page.evaluate(() => window.find('kernel')), false)
  assert.equal(await page.evaluate(() => window.find('integers')), false)
  await page.getByText(/propose a new test/i).press('Enter')
  const rule = box(page, /source rule/i)
  await rule.fill('all sources')
  await rule.press('Enter')
  assert.match(await read(page), /any category/i)
  assert.equal(await page.evaluate(() => window.find('integers')), false)
  await rule.fill('ℤ')
  await rule.press('Enter')
  assert.match(await read(page), /groups only/i)
  await page.getByText(/compare two repairs/i).press('Enter')
  assert.match(await read(page), /every source.*integers/is)
  await follow(page, /follow.*proof/i)
  assert.equal(await question.inputValue(), original)
  assert.match(await read(page), /p₁.*q₁/is)
  await page.getByText(/test the proposal/i).press('Enter')
  assert.match(await read(page), /singleton.*identity.*zero map/is)
  await box(page, /your argument/i).fill('What does evaluation give?')
  await page.getByText(/prove.*integer/i).press('Enter')
  assert.match(await read(page), /r\(zw\) = r\(z\)r\(w\)/)
  const mixed = box(page, /mixed readings/i)
  await mixed.fill('Can I undo x on the left?')
  await page.getByText(/solve.*mixed/i).press('Enter')
  assert.match(await read(page), /g⁻¹h/)
  assert.equal(await page.evaluate(() => window.find('kernel')), false)
  await fits(page)
  await follow(page, /return.*source rule/i)
  await focused(rule)
  assert.equal(await rule.inputValue(), 'ℤ')
  await follow(page, /return.*exercise 11/i)
  await focused(task)
  assert.equal(await question.inputValue(), original)
  assert.equal(await task.inputValue(), 'I need two arguments here.')
  assert.equal(await page.evaluate(() => window.find('kernel')), false)
  assert.equal(await page.evaluate(() => window.find('r(zw)')), false)
  await page.getByText(/compare.*exercise/i).press('Enter')
  assert.match(await read(page), /kernel.*inclusion.*integer test/is)
  await fits(page)
})

test('a lattice proposal carries its own proof and links back from its integer prerequisite', async t => {
  const page = await open(t, '#point')
  await page.getByText(/propose a new test/i).press('Enter')
  assert.match(await read(page), /u : S → P.*p₂ ∘ u = b.*\bu\b.*\blift\b.*\(a, b\)/is)
  const rule = box(page, /source rule/i)
  await rule.fill('ℤ × ℤ')
  await rule.press('Enter')
  await page.getByText(/examine.*proposal/i).press('Enter')
  await page.getByText(/prove.*lattice/i).press('Enter')
  assert.match(await read(page), /first axis.*v ∘ π = u/is)
  await follow(page, /integer test for groups/i)
  await page.getByRole('heading', { name: /one group detect/i }).waitFor()
  await page.getByText(/prove.*integer/i).press('Enter')
  await follow(page, /return.*source rule/i)
  await focused(rule)
  assert.equal(await rule.inputValue(), 'ℤ × ℤ')
  await rule.fill('ℤ/2ℤ × ℤ/2ℤ')
  await rule.press('Enter')
  assert.match(await read(page), /ungraded/i)
  assert.equal(await page.evaluate(() => window.find('first axis')), false)
  await fits(page)
})

test('each step offers its own proof and scope only on demand', async t => {
  const page = await open(t, '#sets')
  for (const [next, resources] of [
    [null, [
      [/dial pairing/i, 'Arche.PairCodes.dial'],
      [/pairing certificate/i, 'theorem switches']
    ]],
    [/try one point/i, [
      [/singleton argument/i, 'Arche.OneProbe.singletonTest'],
      [/failed test/i, 'Arche.OneProbe.missedRow'],
      [/smith.*question/i, 'S.p116-119.q01']
    ]],
    [/follow.*proof/i, [
      [/evaluation proof/i, 'Arche.OneProbe.evaluation'],
      [/integer proof/i, 'Arche.OneProbe.oneSourceIff'],
      [/mixed solution/i, 'Arche.OneProbe.mixedReadings'],
      [/integer certificate/i, 'theorem inverseMap']
    ]],
    [/take on exercise/i, [
      [/original challenge/i, 'x.grp.products.direct-product.11'],
      [/kernel solution/i, 'x.grp.products.direct-product.11.solution'],
      [/exercise certificate/i, 'theorem directExerciseProductMapByKernelAndIntegers'],
      [/comparison/i, 'grp.products.cyclic-probe.comparison']
    ]]
  ]) {
    if (next) await follow(page, next)
    const evidence = page.getByText(/sources and evidence/i)
    await evidence.press('Enter')
    for (const [name, expected] of resources) {
      const link = page.getByRole('link', { name })
      const content = await readFile(new URL(await link.getAttribute('href'), page.url()), 'utf8')
      assert.ok(content.includes(expected), String(name))
    }
    await fits(page)
    await evidence.press('Enter')
    assert.equal(await page.evaluate(() => window.find('kernel solution')), false)
  }
})

test('keyboard detours land at the opening, then restore the field without reopening the solution', async t => {
  const page = await open(t, '#groups')
  const task = box(page, /exercise 11/i)
  await task.fill('What happens if I change the source?')
  await page.getByText(/compare.*exercise/i).press('Enter')
  assert.match(await read(page), /kernel/i)
  for (const link of [/visit the desk/i, /follow.*proof/i]) {
    await follow(page, link)
    const heading = page.getByRole('heading', { level: 1 })
    const bounds = await heading.boundingBox()
    assert.ok(bounds.y >= 0 && bounds.y + bounds.height <= 740, 'new passage starts in view')
  }
  await follow(page, /return.*exercise 11/i)
  await focused(task)
  assert.equal(await page.evaluate(() => window.find('kernel')), false)
  assert.equal(await task.inputValue(), 'What happens if I change the source?')
})

test('a direct group reading has no callback to a skipped example or dependence on a prior attempt', async t => {
  const page = await open(t, '#probe')
  assert.doesNotMatch(await read(page), /reappears|revisit|on the desk|return to your desk/i)
  await page.getByRole('radio', { name: /know.*product property/i }).press('Space')
  assert.doesNotMatch(await read(page), /zip.*together/i)
  assert.match(await read(page), /q₁.*q₂.*every.*group S/is)
  await follow(page, /take on exercise/i)
  assert.match(await read(page), /subgroups.*reminders.*q₁/is)
  assert.equal(await page.evaluate(() => window.find('kernel')), false)
  assert.equal(await box(page, /exercise 11/i).inputValue(), '')
  await fits(page)
})

test('unrecognised private writing survives a detour without entering public output, requests or logs', async t => {
  const page = await open(t)
  const secret = 'private-test-4938'
  const note = '<img src="' + secret + '"> ' + secret
  const emitted = []
  page.on('console', message => emitted.push(message.text()))
  page.on('request', request => emitted.push(request.url(), request.postData() || ''))
  await box(page, /open question/i).fill(note)
  await follow(page, /know pairing/i)
  await page.getByText(/propose a new test/i).press('Enter')
  const rule = box(page, /source rule/i)
  await rule.fill(note)
  await rule.press('Enter')
  assert.match(await read(page), /ungraded/i)
  await follow(page, /follow.*proof/i)
  await follow(page, /return.*source rule/i)
  assert.equal(await rule.inputValue(), note)
  assert.equal(await box(page, /open question/i).inputValue(), note)
  emitted.push(page.url(), await readFile(url, 'utf8'))
  assert.ok(emitted.every(item => !item.includes(secret)))
  await page.reload()
  assert.equal(await box(page, /open question/i).inputValue(), '')
  await follow(page, /know pairing/i)
  await page.getByText(/propose a new test/i).press('Enter')
  assert.equal(await rule.inputValue(), '')
})

test('without script the challenge, notes, workings and a way back are still available offline', async t => {
  const page = await open(t, '', false)
  const task = box(page, /exercise 11/i)
  await follow(page, /start.*exercise 11/i)
  await task.fill('What if I cannot use an inverse?')
  await follow(page, /visit the desk/i)
  await page.getByText(/propose a new test/i).press('Enter')
  await page.getByText(/compare two repairs/i).press('Enter')
  await follow(page, /follow.*proof/i)
  await page.getByText(/prove.*integer/i).press('Enter')
  await follow(page, /take on exercise/i)
  assert.equal(await task.inputValue(), 'What if I cannot use an inverse?')
  assert.doesNotMatch(await read(page), /kernel/i)
  await page.getByText(/compare.*exercise/i).press('Enter')
  assert.match(await read(page), /kernel.*inclusion/is)
  await fits(page)
})

test('a folded proposal returns to its disclosure without surprising the reader with a previous answer', async t => {
  const page = await open(t, '#point')
  const proposal = page.getByText(/propose a new test/i)
  await proposal.press('Enter')
  const rule = box(page, /source rule/i)
  await rule.fill('all sources')
  await rule.press('Enter')
  await proposal.press('Enter')
  await follow(page, /follow.*proof/i)
  await follow(page, /return.*source rule/i)
  await focused(proposal)
  assert.equal(await page.evaluate(() => window.find('all sources')), false)
  await proposal.press('Enter')
  assert.equal(await rule.inputValue(), 'all sources')
})

test('knowing composition alone never skips the group explanation, even offline without scripts', async t => {
  const page = await open(t, '', false)
  await page.getByRole('radio', { name: /know composition/i }).press('Space')
  assert.doesNotMatch(await read(page), /list of cues/i)
  assert.match(await read(page), /zip.*together/i)
})

test('opening local proof evidence leaves the working exercise in its own tab', async t => {
  const page = await open(t, '#groups')
  const attempt = box(page, /exercise 11/i)
  await attempt.fill('I still need the second part.')
  await page.getByText(/sources and evidence/i).press('Enter')
  const opened = Promise.race([
    page.waitForEvent('popup'), page.waitForEvent('download'), page.waitForEvent('framenavigated')
  ])
  await follow(page, /exercise certificate/i)
  await opened
  assert.ok(page.url().includes('product-return.html'))
  assert.equal(await attempt.inputValue(), 'I still need the second part.')
})

test('cold exercise entry offers the missing background separately and keeps the construction hidden', async t => {
  const page = await open(t, '#groups')
  const intro = await read(page)
  assert.match(intro, /homomorphisms.*subgroups.*coordinatewise multiplication.*reminders.*q₁/is)
  assert.doesNotMatch(intro, /kernel|inclusion|integer powers|gⁿ/i)
  const task = box(page, /exercise 11/i)
  await task.fill('What can rule out a collision?')
  const facts = page.getByText(/reminder.*injectivity/i)
  await facts.press('Enter')
  assert.match(await read(page), /kernel.*subgroup.*identity.*injective/is)
  assert.doesNotMatch(await read(page), /kernel of θ|inclusion|gⁿ|integer powers/i)
  await fits(page)
  await facts.press('Enter')
  assert.equal(await page.evaluate(() => window.find('kernel')), false)
  await page.getByText(/reminder.*ℤ/i).press('Enter')
  assert.match(await read(page), /integer powers.*m\s*\+\s*n/is)
  assert.doesNotMatch(await read(page), /kernel|n ↦ gⁿ/i)
  await fits(page)
  await follow(page, /visit the desk/i)
  await follow(page, /return.*exercise 11/i)
  await focused(task)
  assert.equal(await task.inputValue(), 'What can rule out a collision?')
  assert.doesNotMatch(await read(page), /kernel|integer powers/i)
})

test('take a single cue to the group object question, keeping the desk attempt open', async t => {
  const page = await open(t, '#point')
  const prediction = box(page, /prediction/i)
  await prediction.fill('Who supplies the pair?')
  const [visit] = await Promise.all([
    page.waitForEvent('popup'), follow(page, /try three entries/i)
  ])
  await visit.waitForLoadState()
  assert.match(visit.url(), /internal-groups.html$/)
  assert.match(await read(visit), /6, 4, 1/)
  assert.doesNotMatch(await read(visit), /e = m ∘ ⟨e, f⟩/)
  await visit.close()
  assert.equal(await prediction.inputValue(), 'Who supplies the pair?')
})
