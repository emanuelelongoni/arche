const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true) {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ offline: true, javaScriptEnabled,
    viewport: { width: 320, height: 720 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const page = await context.newPage()
  await page.goto(pathToFileURL('library/study/forks.html').href + anchor)
  return page
}

const read = page => page.getByRole('main').innerText()
const reveal = (page, name) => page.getByText(name).press('Enter')
const follow = (page, name) => page.getByRole('link', {name}).press('Enter')
const field = (page, name) => page.getByRole('textbox', {name})
const fits = async page => assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth))

test('trace three renamings and return to the attempted filing rule', async t => {
  const page = await open(t)
  const attempt = field(page, /my filing/i)
  assert.match(await read(page), /1\s+a\s+b\s+2\s+b\s+c\s+3\s+d\s+d/)
  await attempt.fill('I counted three folders')
  assert.equal(await page.evaluate(() => window.find('transitivity')), false)
  await reveal(page, /^Filing hint 1/)
  await reveal(page, /^Filing hint 2/)
  assert.doesNotMatch(await read(page), /\{a, b, c\}/)
  await reveal(page, /^Sort the names/)
  assert.match(await read(page), /\(a, c\).*transitivity.*\{a, b, c\}.*\{d\}.*row 2/s)
  await fits(page)
  await follow(page, /revisit my filing/i)
  assert.equal(await attempt.inputValue(), 'I counted three folders')
  assert.ok(await attempt.evaluate(el => document.activeElement === el))
})

for (const scripted of [true, false]) {
  test('visit class equality and resume the two universal tests, scripts ' + scripted, async t => {
    const page = await open(t, '#maps', scripted)
    await page.getByRole('radio', {name: /know classes/}).check()
    assert.match(await read(page), /f, g.*X → Y.*k ∘ f = k ∘ g.*f ∘ t = g ∘ t/s)
    const attempt = field(page, /my two/i)
    await attempt.fill('Which way should u go?')
    await reveal(page, /^Maps hint 1/)
    const [classes] = await Promise.all([
      page.waitForEvent('popup'), follow(page, /visit the class test/i)
    ])
    await classes.waitForLoadState()
    assert.match(classes.url(), /set-quotients.html#comparison$/)
    assert.match(await read(classes), /π.*Q/s)
    await classes.close()
    await reveal(page, /^Maps hint 2/)
    assert.doesNotMatch(await read(page), /u\(\[y\]\) = k\(y\)/)
    await reveal(page, /^Follow both/)
    assert.match(await read(page), /equivalence relation.*u\(\[y\]\) = k\(y\).*e ∘ v = t/s)
    assert.ok(await page.getByRole('img', {name: /from X.*from E/i}).isVisible())
    await fits(page)
    await follow(page, /resume my two/i)
    assert.equal(await attempt.inputValue(), 'Which way should u go?')
    assert.ok(await attempt.evaluate(el => document.activeElement === el))
  })
}

for (const scripted of [true, false]) {
  test('distinguish a consistent labelling from the quotient, scripts ' + scripted, async t => {
    const page = await open(t, '#press', scripted)
    const attempt = field(page, /my order/i)
    await attempt.fill('One colour should work')
    await reveal(page, /^Press hint 1/)
    await reveal(page, /^Press hint 2/)
    assert.doesNotMatch(await read(page), /red, red, red, blue/i)
    await reveal(page, /^Check the print order/)
    assert.match(await read(page), /red, red, red, blue.*one colour.*coequaliser/s)
    await fits(page)
    await follow(page, /return to my order/i)
    assert.equal(await attempt.inputValue(), 'One colour should work')
    await follow(page, /back to my filing/i)
    assert.ok(await field(page, /my filing/i).evaluate(el => document.activeElement === el))
  })
}

test('inspect the missed row and the general proofs then return to the same draft', async t => {
  const page = await open(t)
  const attempt = field(page, /my filing/i)
  await attempt.fill('Try a different archive')
  await reveal(page, /^Filing hint 1/)
  assert.equal(await page.evaluate(() => window.find('Arche.Forks')), false)
  await reveal(page, /^Sources and evidence/)
  for (const [name, pattern] of [
    ['Missed row', /Arche\.Forks\.conflict/],
    ['Equivalence closure', /Theorem 63/],
    ['Equaliser', /Example \(1\)/],
    ['Coequaliser', /Theorem 73/],
    ['Lean source', /theorem discount/],
    ['Public import', /#print axioms Arche.Forks.bothTests/],
    ['Proof guide', /M019\/S.p149-152/]
  ]) {
    const arrival = Promise.race([
      page.waitForEvent('popup').then(tab => ({ tab })),
      page.waitForEvent('download').then(download => ({ download }))
    ])
    await page.getByRole('link', {name, exact: true}).press('Enter')
    const {tab, download} = await arrival
    if (tab) {
      assert.equal(await tab.evaluate(() => window.opener === null), true)
      assert.match(await tab.locator('body').innerText(), pattern)
      await tab.close()
    } else {
      let content = ''
      for await (const chunk of await download.createReadStream()) content += chunk
      assert.match(content, pattern)
    }
  }
  await fits(page)
  await follow(page, /return to the ledger notes/i)
  assert.ok(await attempt.evaluate(el => document.activeElement === el))
  assert.equal(await attempt.inputValue(), 'Try a different archive')
  assert.match(await read(page), /Where else does/)
  assert.doesNotMatch(await read(page), /red, red, red, blue/i)
})

test('cold reader can reconstruct the example without opening the filing solution', async t => {
  const page = await open(t, '#maps', false)
  await page.getByRole('radio', {name: /know classes/}).check()
  await reveal(page, /^Follow both/)
  assert.match(await read(page), /first two rows.*one sitter.*another.*only the third row/s)
  assert.doesNotMatch(await read(page), /red against red/)
  await fits(page)
})

test('the coequaliser proof uses classes without assuming initial objects', async t => {
  const page = await open(t, '#maps')
  await reveal(page, /^Sources and evidence/)
  const { execFileSync } = require('node:child_process')
  const { fileURLToPath } = require('node:url')
  const link = page.getByRole('link', {name: 'Factorisation proof', exact: true})
  const file = fileURLToPath(new URL(await link.getAttribute('href'), page.url()))
  const route = JSON.parse(execFileSync('python3', ['-c', `
import json, sys, yaml
from pathlib import Path
path = Path(sys.argv[1])
proof = yaml.safe_load(path.read_text())
needed = set()
def visit(atom):
    for edge in atom.get("requires", []):
        key = edge["atom"]
        if key not in needed:
            needed.add(key)
            child, = path.parents[1].glob("*/" + key + ".yaml")
            visit(yaml.safe_load(child.read_text()))
visit(proof)
print(json.dumps(dict(target=proof["proves"], needs=sorted(needed),
                      links=[r["target"] for r in proof.get("relations", [])])))
`, file], { encoding: 'utf8' }))
  assert.equal(route.target, 'cat.forks.coequaliser')
  for (const key of ['maps', 'projection', 'class-test']) {
    assert.ok(route.needs.includes('cat.quotients.' + key))
  }
  for (const key of ['class-law', 'candidate', 'ends']) {
    assert.ok(!route.needs.includes('cat.quotients.' + key))
  }
  assert.ok(route.links.includes('cat.quotients.class-law'))
})
