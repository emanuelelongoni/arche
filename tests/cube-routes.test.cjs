const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor, javaScriptEnabled) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 680 } })
  context.setDefaultTimeout(2500)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/cube-routes.html').href + anchor)
  return page
}
const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', { name }).press('Enter')
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

for (const scripted of [true, false]) {
  test('find the missing number, consult the cube and resume the attempt, scripts ' + scripted, async t => {
    const page = await open(t, '#missing', scripted)
    assert.match(await read(page), /∛2.*ℚ.*X³ − 2.*normal closure/s)
    assert.match(await read(page), /K = E\?/)
    assert.doesNotMatch(await read(page), /missing number|missing hint|K stops short|ζ cannot/i)
    const work = page.getByRole('textbox', { name: /field/i })
    await work.fill('Can I divide two roots?')
    await reveal(page, /^Root hint 1/)
    await reveal(page, /^Root hint 2/)
    if (scripted) assert.equal(await page.evaluate(() => window.find('ℚ(a, ζ)')), false)
    assert.doesNotMatch(await read(page), /ℚ\(a, ζ\)|six permutations/)
    const [next] = await Promise.all([page.waitForEvent('popup'), follow(page, /three targets/i)])
    await next.waitForLoadState()
    assert.match(next.url(), /root-choices\.html#cube$/)
    await next.close()
    await reveal(page, /^Account for/)
    assert.match(await read(page), /ζ³.*ζ²a.*ζa.*ℚ\(a, ζ\).*normal closure/s)
    await fits(page)
    await follow(page, /proposal/i)
    assert.match(page.url(), /#fld\.cube\.short$/)
    assert.match(await page.evaluate(() => document.activeElement.innerText), /K = E\?/)
    await follow(page, /resume the field/i)
    assert.equal(await work.inputValue(), 'Can I divide two roots?')
  })
}

for (const scripted of [true, false]) {
  test('challenge the suggested permutation before checking whether it exists, scripts ' + scripted, async t => {
    const page = await open(t, '#moves', scripted)
    assert.match(await read(page), /ζ = exp\(2πi\/3\).*x₀ = a.*x₁ = ζa.*x₂ = ζ²a/s)
    const work = page.getByRole('textbox', { name: /permutation/i })
    await work.fill('The root must still solve the same equation.')
    await reveal(page, /^Move hint 1/)
    await reveal(page, /^Move hint 2/)
    assert.doesNotMatch(await read(page), /all six|degree six|index two/i)
    await reveal(page, /^Test the proposed/)
    assert.match(await read(page), /only.*identity.*injective.*divisible.*six.*S₃/is)
    await fits(page)
    await follow(page, /resume the permutation/i)
    assert.match(await work.inputValue(), /equation/)
  })
}

for (const scripted of [true, false]) {
  test('enter with the subgroup question and recover the series, scripts ' + scripted, async t => {
    const page = await open(t, '#series', scripted)
    assert.match(await read(page), /ζ = exp\(2πi\/3\).*x₀ = a.*x₁ = ζa.*x₂ = ζ²a/s)
    const work = page.getByRole('textbox', { name: /series/ })
    await work.fill('What exactly is fixed?')
    assert.match(await read(page), /both factors.*cyclic.*abelian/is)
    assert.doesNotMatch(await read(page), /G ⊇ H|abelian factors/)
    await reveal(page, /^Series hint 1/)
    await reveal(page, /^Series hint 2/)
    assert.doesNotMatch(await read(page), /G ⊇ H|H has order/)
    if (scripted) assert.equal(await page.evaluate(() => window.find('nonabelian')), false)
    await reveal(page, /^Read the fields/)
    assert.match(await read(page), /shift.*G ⊇ H.*index two.*cyclic.*solvable.*noncommuting/is)
    assert.match(await read(page), /characteristic zero.*normal closure.*cyclic/s)
    await follow(page, /proposal/i)
    assert.match(page.url(), /#fld\.cube\.commute$/)
    assert.match(await page.evaluate(() => document.activeElement.innerText), /both factors.*cyclic.*abelian/is)
    await follow(page, /resume the series/i)
    assert.equal(await work.inputValue(), 'What exactly is fixed?')
    await fits(page)
  })
  test('try a different swap cold and return to the real root, scripts ' + scripted, async t => {
    const page = await open(t, '#exchange', scripted)
    assert.match(await read(page), /ζ = exp\(2πi\/3\).*x₀ = a.*x₁ = ζa.*x₂ = ζ²a/s)
    const work = page.getByRole('textbox', { name: /swap/ })
    await work.fill('The quotient should turn upside down.')
    await reveal(page, /^Swap hint 1/)
    await reveal(page, /^Swap hint 2/)
    assert.doesNotMatch(await read(page), /σ\(ζ\) =|σ² =/)
    await reveal(page, /^Compare the swap/)
    assert.match(await read(page), /σ\(ζ\) = .*ζ².*σ² = .*identity.*K/is)
    await fits(page)
    await follow(page, /back to the field/i)
    assert.match(page.url(), /#missing$/)
    await follow(page, /^4 · Exchange$/)
    assert.equal(await work.inputValue(), 'The quotient should turn upside down.')
  })
}

test('start without the labels or later answers, then revisit the attempt', async t => {
  const page = await open(t, '', false)
  assert.doesNotMatch(await read(page), /x₁ = ζa|ℚ\(ζ\)|S₃/)
  const work = page.getByRole('textbox', { name: /field/ })
  await work.fill('An ingredient with cube 1')
  await follow(page, /^2 · Moves$/)
  assert.match(await read(page), /x₁ = ζa/)
  assert.doesNotMatch(await read(page), /G ⊇ H|all six/)
  await follow(page, /^1 · One root/)
  assert.equal(await work.inputValue(), 'An ingredient with cube 1')
})

for (const [anchor, answer, title, expected] of [
  ['missing', /^Account for/, /Closure certificate/, /CubeRoutes\.lean$/],
  ['moves', /^Test the proposed/, /Action certificate/, /CubeRoutes\.lean$/],
  ['series', /^Read the fields/, /Series evidence/, /cube-routes\.md$/],
  ['exchange', /^Compare the swap/, /Swap import/, /cube_routes\.lean$/],
]) {
  test('visit evidence by keyboard from ' + anchor + ' and preserve the attempt', async t => {
    const page = await open(t, '#' + anchor, true)
    await page.setViewportSize({width:1024,height:740})
    const work = page.getByRole('textbox')
    await work.fill('Check my formula on return')
    await reveal(page, answer)
    const link = page.getByRole('link',{name:title})
    assert.equal(await link.getAttribute('target'), '_blank')
    assert.match(await link.getAttribute('rel'), /noopener/)
    const [next] = await Promise.all([page.waitForEvent('popup'),link.press('Enter')])
    await next.waitForLoadState()
    assert.match(next.url(), expected)
    assert.match(await next.locator("body").innerText(), /CubeRoutes/)
    await next.close()
    assert.equal(await work.inputValue(), 'Check my formula on return')
    assert.match(page.url(), new RegExp('#'+anchor+'$'))
  })
}

for (const [anchor,panel,name,location] of [
  ['moves', /^Move hint 2/, /the relay/, /tower-basis\.html#relay$/],
  ['series', /^Groups I need/, /permutation chain/, /factors\.html#chain$/],
  ['series', /^Groups I need/, /field and subgroup diagram/, /fixing\.html#diamond$/],
]) {
  test('resume the same open question after ' + name, async t => {
    const page = await open(t, '#' + anchor, false)
    const work = page.getByRole('textbox')
    await work.fill('How big is the group?')
    await reveal(page, panel)
    const [next] = await Promise.all([page.waitForEvent('popup'),follow(page,name)])
    await next.waitForLoadState()
    assert.match(next.url(), location)
    assert.ok(await next.getByRole('main').isVisible())
    await next.close()
    await fits(page)
    assert.equal(await work.inputValue(), 'How big is the group?')
    assert.doesNotMatch(await read(page), /all six|G ⊇ H/i)
  })
}
