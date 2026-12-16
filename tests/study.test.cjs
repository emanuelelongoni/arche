// Run from the repository root. See library/study/README.md.
const assert = require('node:assert/strict')
const { test } = require('node:test')
const { readFile } = require('node:fs/promises')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

const entry = pathToFileURL('library/study/orbit-stabiliser.html')

async function openQuestion(t, width = 1000) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ viewport: { width, height: 800 } })
  const page = await context.newPage()
  page.setDefaultTimeout(3000)
  const errors = []
  page.on('pageerror', error => errors.push(error))
  page.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  t.after(() => assert.deepEqual(errors, []))
  await page.goto(entry.href)
  return page
}

test('a reader can choose the short route and try the question privately', async t => {
  const page = await openQuestion(t)
  const read = () => page.getByRole('main').innerText()
  assert.match(await read(), /draft/i)
  assert.match(await read(), /unassessed/i)
  await page.getByRole('radio', { name: /know.*cosets/i }).press('Space')
  assert.match(await read(), /gH/)
  assert.doesNotMatch(await read(), /absorb|injective|surjective|bijection/i)
  const attempt = page.getByRole('textbox', { name: /attempt/i })
  await attempt.fill('Try undoing h.')
  assert.equal(await attempt.inputValue(), 'Try undoing h.')
})

test('without the equality criterion a keyboard reader can learn it and come back', async t => {
  const page = await openQuestion(t, 320)
  const press = key => page.keyboard.press(key)
  const noOverflow = async () => assert.equal(
    await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
  await press('Tab')
  await press('ArrowRight')
  assert.equal(await page.getByRole('link', { name: /coset/i }).count(), 0)
  await press('ArrowLeft')
  assert.match(await page.getByRole('main').innerText(), /two names/i)
  await noOverflow()
  await page.getByRole('textbox').fill('Can I cancel h?')
  await press('Tab')
  await press('Enter')
  assert.match(page.url(), /#cosets$/)
  assert.match(await page.getByRole('main').innerText(), /absorb/i)
  assert.doesNotMatch(await page.getByRole('main').innerText(), /injective|surjective/i)
  await noOverflow()
  await press('Tab')
  await press('Enter')
  assert.match(page.url(), /#question$/)
  await press('Tab')
  assert.equal(await page.getByRole('textbox').inputValue(), 'Can I cancel h?')
  assert.equal(await page.getByRole('textbox').evaluate(field => field === document.activeElement), true)
})

test('hints, named solution and its evidence require separate deliberate reveals', async t => {
  const page = await openQuestion(t, 320)
  const read = () => page.getByRole('main').innerText()
  const reveal = async name => {
    await page.getByText(name).press('Enter')
  }
  assert.equal(await page.evaluate(() => window.find('injective')), false)
  await reveal(/first hint/i)
  await page.getByText(/undo/i).first().waitFor()
  assert.doesNotMatch(await read(), /injective|surjective|bijection|transporter/i)
  await reveal(/second hint/i)
  await page.getByText(/reverse/i).first().waitFor()
  assert.doesNotMatch(await read(), /injective|surjective|bijection|transporter/i)
  await reveal(/show solution/i)
  await page.getByRole('heading', { name: /transporter/i }).waitFor()
  await page.getByRole('heading', { name: /bijection/i }).waitFor()
  assert.match(await read(), /well defined/i)
  assert.match(await read(), /injective/i)
  assert.match(await read(), /surjective/i)
  assert.doesNotMatch(await read(), /grp\.actions/)
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

// Chromium may display a local source file or start a download, depending on MIME type.
async function openSource(page, url) {
  const view = await page.context().newPage()
  const text = await Promise.any([
    view.waitForEvent('download', { timeout: 3000 }).then(async file => readFile(await file.path(), 'utf8')),
    view.goto(url).then(() => view.locator('body').innerText())
  ])
  await view.close()
  return text
}

test('both routes lead to the draft proof, a step map and actual sources', async t => {
  const page = await openQuestion(t)
  for (const route of [/walk.*cosets/i, /know.*cosets/i]) {
    const read = () => page.getByRole('main').innerText()
    await page.getByRole('radio', { name: route }).check()
    await page.getByText(/show solution/i).press('Enter')
    await page.getByText(/sources and evidence/i).press('Enter')
    await page.getByText('grp.actions.orbit-stabiliser.proof-coset-bijection', { exact: true }).waitFor()
    assert.match(await read(), /transporter/)
    assert.match(await read(), /orbitPairing/)
    assert.match(await read(), /independent review/i)
    assert.match(await read(), /owner acceptance/i)
    const sources = await page.getByRole('link').evaluateAll(
      links => links.filter(link => !link.hash).map(link => link.href))
    assert.ok(sources.some(link => link.endsWith('/OrbitStabiliser.lean')))
    assert.ok(sources.some(link => link.endsWith('/grp.actions.orbit-stabiliser.proof-coset-bijection.yaml')))
    for (const link of sources) {
      const record = await openSource(page, link)
      assert.ok(record.length > 0)
      if (link.endsWith('/grp.actions.orbit-stabiliser.proof-coset-bijection.yaml')) {
        assert.match(record, /^status: draft$/m)
        assert.match(record, /^proves: grp\.actions\.orbit-stabiliser-bijection$/m)
        assert.match(record, /Arche\.Lessons\.Actions\.OrbitStabiliser\.orbitPairing/)
      }
    }
    await page.reload()
    assert.doesNotMatch(await read(), /orbitPairing|injective|surjective/i)
  }
})

test('closing a worked answer immediately hides it from Find across study routes', async t => {
  const page = await openQuestion(t)
  for (const [route, button, term] of [
    ['orbit-stabiliser', /show solution/i, 'injective'],
    ['pair-codes', /check the wiring/i, 'North and East both give'],
    ['indets', /compare the pairs with the triple/i, 'undo a substitution'],
    ['straightedge', /compare the two orders/i, 'the tiler'],
    ['finite-towers', /worked solution/i, 'cofinality for divisibility'],
    ['two-point-action', /worked solution/i, 'permutation'],
    ['unique-left-identity', /independent solution/i, 'd = b − be'],
  ]) {
    await page.goto(new URL(route + '.html', entry).href)
    assert.equal(await page.evaluate(text => window.find(text), term), false, route)
    const toggle = page.getByText(button)
    await toggle.press('Enter')
    await page.getByText(term).first().waitFor()
    await toggle.press('Enter')
    assert.equal(await page.evaluate(text => window.find(text), term), false, route)
  }
})

test('resume a question paused in the coset argument with its symbols, goal, example and help', async t => {
  const page = await openQuestion(t, 320)
  const read = () => page.getByRole('main').innerText()
  const draft = page.getByRole('textbox', { name: /attempt/i })
  const goal = page.getByRole('combobox', { name: /open question/i })
  const note = 'I can reach y. How do I compare two names for one set?'

  await page.getByText(/try a lamp/i).press('Enter')
  await page.getByText(/first hint/i).press('Enter')
  await draft.fill(note)
  await goal.selectOption({ label: 'Can I rename a coset?' })
  await page.getByRole('link', { name: /detour/i }).press('Enter')
  assert.match(page.url(), /#cosets$/)
  assert.match(await read(), /a = h.*b = g/)
  await page.getByRole('button', { name: /save.*detour/i }).press('Enter')

  await page.goto(entry.href)
  await page.reload()
  assert.equal(await draft.inputValue(), '')
  assert.doesNotMatch(await read(), /undo|x = off|injective/i)
  await page.getByRole('button', { name: /resume/i }).press('Enter')
  assert.match(await read(), /x = off.*h = press.*y = on/)
  assert.match(await read(), /on your return.*can I rename a coset/i)
  assert.match(await read(), /your lamp.*off.*on/i)
  assert.match(await read(), /undo/i)
  assert.match(await read(), /unassessed/i)
  assert.doesNotMatch(await read(), /reverse the trip|injective/i)
  await page.getByRole('link', { name: /return.*question/i }).press('Enter')
  await page.keyboard.press('Tab')
  assert.equal(await draft.evaluate(node => node === document.activeElement), true)
  assert.equal(await draft.inputValue(), note)
  assert.equal(await goal.evaluate(node => node.selectedOptions[0].label), 'Can I rename a coset?')
  await page.getByText(/show solution/i).press('Enter')
  assert.match(await read(), /doing nothing fixes off/i)
  await page.getByText(/sources and evidence/i).press('Enter')
  await page.getByRole('link', { name: /TwoPointAction.lean/ }).waitFor()
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true)
})

test('skip the example on return, even from a saved detour, and keep that shorter route', async t => {
  const page = await openQuestion(t)
  const read = () => page.getByRole('main').innerText()
  const resume = () => page.getByRole('button', { name: /resume/i }).click()
  const short = page.getByRole('radio', { name: /know.*cosets/i })
  const note = 'I have an idea for the pairing.'
  await page.getByRole('textbox').fill(note)
  await page.getByText(/try a lamp/i).click()
  await page.getByRole('link', { name: /detour/i }).click()
  await page.getByRole('button', { name: /save.*detour/i }).click()
  await page.goto(entry.href)
  await page.reload()
  await short.check()
  await resume()
  assert.equal(await page.getByRole('heading', { name: /try it/i }).evaluate(
    h => h === document.activeElement), true)
  assert.equal(await page.getByRole('textbox').inputValue(), note)
  assert.doesNotMatch(await read(), /lamp|absorb|as you saw/i)
  assert.match(await read(), /gH.*representative/)
  await page.getByRole('button', { name: /^save attempt$/i }).click()
  await page.reload()
  await resume()
  assert.equal(await short.isChecked(), true)
  assert.doesNotMatch(await read(), /lamp|absorb|as you saw/i)
  assert.match(await read(), /unassessed/i)
  await page.reload()
  await page.getByRole('radio', { name: /walk.*cosets/i }).click()
  await resume()
  assert.equal(await short.isChecked(), false)
  assert.match(await read(), /absorb/i)
  assert.doesNotMatch(await read(), /your lamp/i)
})

test('edit and revisit a saved revision without reopening help, then discard the whole history', async t => {
  const page = await openQuestion(t)
  const read = () => page.getByRole('main').innerText()
  const draft = page.getByRole('textbox')
  const save = () => page.getByRole('button', { name: /^save attempt$/i }).click()
  const resume = () => page.getByRole('button', { name: /resume/i }).click()
  await page.getByText(/first hint/i).click()
  await save()
  await page.reload()
  await resume()
  assert.match(await read(), /no .*saved attempt/i)
  await draft.fill('Can I cancel h?')
  await save()
  await page.getByText(/^second hint$/i).click()
  await page.getByText(/^second hint$/i).click()
  await page.getByText(/show solution/i).click()
  await draft.fill('I should act by the inverse first.')
  await page.getByRole('combobox', { name: /self-report/i }).selectOption({ label: 'Still unsure' })
  await save()
  await page.reload()
  await resume()
  assert.equal(await draft.inputValue(), 'I should act by the inverse first.')
  assert.match(await read(), /help opened.*second hint.*solution/i)
  assert.match(await read(), /unassessed/i)
  assert.doesNotMatch(await read(), /reverse the trip|injective/i)
  assert.equal(await page.getByRole('combobox', { name: /self-report/i }).evaluate(
    box => box.selectedOptions[0].label), 'Still unsure')
  await page.getByRole('combobox', { name: /revision/i }).selectOption({ label: 'Revision 1' })
  await resume()
  assert.equal(await draft.inputValue(), 'Can I cancel h?')
  assert.doesNotMatch(await read(), /help opened.*second hint/i)
  const discard = page.getByRole('button', { name: /discard/i })
  page.once('dialog', dialog => dialog.dismiss())
  await discard.click()
  assert.equal(await draft.inputValue(), 'Can I cancel h?')
  page.once('dialog', dialog => dialog.accept())
  await discard.click()
  assert.equal(await draft.inputValue(), '')
  await page.reload()
  await resume()
  assert.match(await read(), /no .*saved attempt/i)
  assert.equal(await draft.inputValue(), '')
})

test('the public question download and fresh shared page never carry a private revision or path', async t => {
  const page = await openQuestion(t, 320)
  const diagnostics = []
  page.on('console', message => diagnostics.push(message.text()))
  const leak = /never-share|journal-934|file:\/\/|Revision [0-9]|Help opened ·|injective/i
  const getPublicCopy = async () => {
    const download = page.waitForEvent('download', { timeout: 3000 })
    await page.getByRole('button', { name: /download.*public/i }).press('Enter')
    return readFile(await (await download).path(), 'utf8')
  }
  const clean = await getPublicCopy()
  const draft = page.getByRole('textbox')
  const note = '<img src="file:///never-share/journal-934" onerror="console.log(934)">'
  await draft.fill(note)
  await page.getByText(/first hint/i).click()
  await page.getByText(/show solution/i).click()
  await page.getByRole('button', { name: /^save attempt$/i }).click()
  await page.reload()
  await page.getByRole('button', { name: /resume/i }).click()
  assert.equal(await draft.inputValue(), note)
  assert.equal(await getPublicCopy(), clean)
  assert.doesNotMatch(clean, leak)
  assert.doesNotMatch(clean, /<script|<form|<input|<textarea/i)
  const shared = await page.context().newPage()
  await shared.goto(page.url())
  assert.equal(await shared.getByRole('textbox').inputValue(), '')
  assert.doesNotMatch(await shared.getByRole('main').innerText(), leak)
  await shared.setContent(clean)
  const question = await shared.getByRole('main').innerText()
  assert.match(question, /stabiliser/i)
  assert.match(question, /pair.*cosets.*orbit/i)
  assert.match(question, /representative/i)
  assert.doesNotMatch(question, leak)
  const plain = await page.context().browser().newContext({ javaScriptEnabled: false })
  const sample = await plain.newPage()
  await sample.goto(entry.href)
  await sample.getByRole('link', { name: /public question/i }).press('Enter')
  await sample.waitForURL('**/orbit-question.html')
  const published = await sample.getByRole('main').innerText()
  assert.equal(published.replace(/\s+/g, ' '), question.replace(/\s+/g, ' '))
  assert.doesNotMatch(await sample.content(), leak)
  await plain.close()
  assert.doesNotMatch(diagnostics.join(' '), leak)
})

test('a blocked save keeps the attempt readable and reports no note, exception or private path', async t => {
  const host = await openQuestion(t)
  const reader = await host.context().newPage()
  const diagnostics = []
  reader.on('console', message => diagnostics.push(message.text()))
  reader.on('pageerror', error => diagnostics.push(error.message))
  // Serve the same files locally in a real sandboxed, opaque browser origin.
  await reader.route('**/*', route => {
    const url = new URL(route.request().url())
    assert.equal(url.origin, 'https://study.invalid')
    return route.fulfill({
      path: 'library/study' + url.pathname,
      headers: { 'Content-Security-Policy': 'sandbox allow-scripts' }
    })
  })
  await reader.goto('https://study.invalid/orbit-stabiliser.html')
  const note = 'I keep a private-984 sketch at file:///journal-753.'
  const draft = reader.getByRole('textbox')
  await draft.fill(note)
  await reader.getByRole('button', { name: /^save attempt$/i }).click()
  assert.match(await reader.getByRole('main').innerText(), /could not save/i)
  assert.equal(await draft.inputValue(), note)
  await reader.getByRole('link', { name: /detour/i }).click()
  await reader.getByRole('link', { name: /return.*question/i }).click()
  assert.equal(await draft.inputValue(), note)
  assert.doesNotMatch([await reader.getByRole('main').innerText(), ...diagnostics].join(' '),
    /private-984|journal-753|SecurityError|file:\/\//i)
})

test('after the example is withdrawn the same question can resume without a stale callback', async t => {
  const page = await openQuestion(t)
  const next = await page.context().newPage()
  next.setDefaultTimeout(3000)
  const errors = []
  next.on('pageerror', error => errors.push(error.message))
  let html = await readFile(entry, 'utf8')
  await next.route('**/*', route => {
    const url = new URL(route.request().url())
    assert.equal(url.origin, 'https://study.invalid')
    if (url.pathname === '/orbit-stabiliser.html') {
      return route.fulfill({ contentType: 'text/html', body: html })
    }
    return route.fulfill({ path: 'library/study' + url.pathname })
  })
  await next.goto('https://study.invalid/orbit-stabiliser.html')
  await next.getByText(/try a lamp/i).click()
  await next.getByText(/first hint/i).click()
  await next.getByText(/second hint/i).click()
  await next.getByText(/show solution/i).click()
  const note = 'I have a candidate for H.'
  await next.getByRole('textbox').fill(note)
  await next.getByRole('button', { name: /^save attempt$/i }).click()

  // Test-only replacements reuse the same controls but change the help.
  const source = html
  html = source.replace('Start in the dark.', 'Start with the lamp lit.')
    .replace('You know one way home.', 'Try a different way home.')
    .replace('Sort the moves by destination.', 'Look at each destination in turn.')
  await next.reload()
  await next.getByRole('button', { name: /resume/i }).click()
  assert.equal(await next.getByRole('textbox').inputValue(), note)
  const updated = await next.getByRole('main').innerText()
  assert.doesNotMatch(updated, /lamp lit|your lamp|different way home|help opened · .*first hint|help opened · .*solution/i)
  assert.match(updated, /help opened · second hint/i)
  assert.match(updated, /reverse the trip/i)
  assert.match(updated, /help has changed/i)
  await next.getByText(/first hint/i).click()
  assert.match(await next.getByRole('main').innerText(), /different way home/i)
  html = source
  // Test-only edition omitting the entire optional example.
  html = html.replace(/<details[^>]*>\s*<summary>Try a lamp<\/summary>[\s\S]*?<\/details>/, '')
  await next.reload()
  await next.getByRole('button', { name: /resume/i }).click()
  assert.equal(await next.getByRole('textbox').inputValue(), note)
  const read = await next.getByRole('main').innerText()
  assert.match(read, /stabiliser.*subgroup/)
  assert.doesNotMatch(read, /lamp|toggle|press|as you saw|could not resume/i)
  // A different version of the argument itself must not inherit that history.
  const original = html
  html = html.replaceAll('<var>h</var>', '<var>u</var>')
  await next.reload()
  await next.getByRole('button', { name: /resume/i }).click()
  assert.equal(await next.getByRole('textbox').inputValue(), '')
  assert.match(await next.getByRole('main').innerText(), /question has changed/i)
  await next.getByRole('textbox').fill('A different starting point.')
  await next.getByRole('button', { name: /^save attempt$/i }).click()
  assert.match(await next.getByRole('main').innerText(), /revision 1 saved/i)
  await next.reload()
  await next.getByRole('button', { name: /resume/i }).click()
  assert.equal(await next.getByRole('textbox').inputValue(), 'A different starting point.')
  next.once('dialog', dialog => dialog.accept())
  await next.getByRole('button', { name: /discard/i }).click()
  assert.equal(await next.getByRole('textbox').inputValue(), '')
  assert.match(await next.getByRole('main').innerText(), /other version.*kept/i)
  html = original
  await next.reload()
  await next.getByRole('button', { name: /resume/i }).click()
  assert.equal(await next.getByRole('textbox').inputValue(), note)
  assert.deepEqual(errors, [])
})

test('discard after storage is revoked still clears the screen and explains what survived', async t => {
  const page = await openQuestion(t)
  const draft = page.getByRole('textbox')
  const note = 'I keep a private-541 sketch at file:///journal-718.'
  await draft.fill(note)
  await page.getByRole('combobox', { name: /open question/i }).selectOption({ label: 'Can I rename a coset?' })
  await page.getByRole('combobox', { name: /self-report/i }).selectOption({ label: 'Still unsure' })
  await page.getByText(/first hint/i).click()
  await page.getByText(/try a lamp/i).click()
  await page.getByRole('button', { name: /^save attempt$/i }).click()
  await page.reload()
  await page.getByRole('button', { name: /resume/i }).click()
  assert.equal(await draft.inputValue(), note)
  await page.getByText(/show solution/i).click()
  // Browser storage can become inaccessible while a restored attempt is on screen.
  await page.evaluate(() => {
    Object.defineProperty(window, 'localStorage', {
      get() { throw new DOMException('file:///journal-718', 'SecurityError') }
    })
  })
  page.once('dialog', dialog => dialog.accept())
  await page.getByRole('button', { name: /discard/i }).click()
  assert.equal(await draft.inputValue(), '')
  const read = await page.getByRole('main').innerText()
  assert.doesNotMatch(read, /on your return|your lamp|help opened ·|undo|injective|file:\/\/|journal-718|private-541/i)
  assert.match(read, /cleared.*could not.*saved/i)
  for (const name of [/open question/i, /self-report/i]) {
    assert.equal(await page.getByRole('combobox', { name }).evaluate(box => box.selectedIndex), 0)
  }
  await page.reload()
  await page.getByRole('button', { name: /resume/i }).click()
  assert.equal(await draft.inputValue(), note)
})

test('discard and resume each require a fresh request to inspect nested evidence', async t => {
  const page = await openQuestion(t)
  const solution = () => page.getByText(/show solution/i).click()
  const evidence = () => page.getByText(/sources and evidence/i).click()
  const read = () => page.getByRole('main').innerText()
  await page.getByRole('textbox').fill('Compare destinations.')
  await page.getByRole('button', { name: /^save attempt$/i }).click()
  await solution()
  await evidence()
  assert.match(await read(), /orbitPairing/)
  // Folding the solution detaches its contents while the evidence is open.
  await solution()
  await page.getByRole('button', { name: /resume/i }).click()
  await solution()
  assert.doesNotMatch(await read(), /orbitPairing/)
  await evidence()
  assert.match(await read(), /orbitPairing/)
  page.once('dialog', dialog => dialog.accept())
  await page.getByRole('button', { name: /discard/i }).click()
  await solution()
  assert.doesNotMatch(await read(), /orbitPairing/)
})
