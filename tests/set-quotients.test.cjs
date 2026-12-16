const assert = require('node:assert/strict')
const { test } = require('node:test')
const { pathToFileURL } = require('node:url')
const { chromium } = require('playwright')

async function open(t, anchor = '', javaScriptEnabled = true, lesson = 'set-quotients') {
  const browser = await chromium.launch()
  t.after(() => browser.close())
  const context = await browser.newContext({ javaScriptEnabled, offline: true,
    viewport: { width: 320, height: 680 } })
  context.setDefaultTimeout(3000)
  context.on('request', request => assert.equal(new URL(request.url()).protocol, 'file:'))
  const p = await context.newPage()
  await p.goto(pathToFileURL('library/study/' + lesson + '.html').href + anchor)
  return p
}

const read = p => p.getByRole('main').innerText()
const follow = (p, name) => p.getByRole('link', { name }).press('Enter')
const fits = async p => assert.ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
const find = (p, term) => p.evaluate(t => window.find(t), term)

test('a ticket distinguishes a bijection from a compatible translation', async t => {
  const p = await open(t)
  assert.match(await read(p), /North.*South.*bijection/is)
  await p.getByRole('img', { name: /via.*Q.*I/ }).waitFor()
  const note = p.getByRole('textbox', { name: /ticket test/i })
  await note.fill('Both stamps are used. Does that settle it?')
  assert.equal(await find(p, 'w(π(a))'), false)
  await p.getByText(/^Ticket hint 1/).press('Enter')
  await p.getByText(/^Ticket hint 2/).press('Enter')
  assert.equal(await find(p, 'w(π(a))'), false)
  const reveal = p.getByText(/^Check the tickets/)
  await reveal.press('Enter')
  assert.match(await read(p), /w\(π\(a\)\).*South.*North.*\{a, b\}.*North/s)
  await fits(p)
  await reveal.press('Enter')
  assert.equal(await find(p, 'w(π(a))'), false)
  await follow(p, /retry the ticket test/i)
  assert.match(await note.inputValue(), /Both stamps/)
})

for (const scripted of [true, false]) {
  test('compare the quotient and image via the two factorisations, scripts ' + scripted, async t => {
    const p = await open(t, '#comparison', scripted)
    await p.getByRole('radio', { name: /know classes/i }).check()
    assert.doesNotMatch(await read(p), /Draw one dot/)
    const comparison = await p.getByRole('region', {name: /open the piles/i}).innerText()
    assert.match(comparison, /π.*im f.*h ∘ π.*k ∘ r/s)
    assert.match(comparison, /u ∘ π.*π first.*u\(π\(a\)\) = r\(a\).*Find a bijection/s)
    const note = p.getByRole('textbox', { name: /two proofs/i })
    await note.fill('Does uniqueness apply with the quotient itself as target?')
    await p.getByText(/^Arrow hint 1/).press('Enter')
    assert.doesNotMatch(await read(p), /v ∘ u/)
    await p.getByText(/^Arrow hint 2/).press('Enter')
    await p.getByText(/^Compare by arrows/).press('Enter')
    assert.match(await read(p), /initial.*h\(\[a\]\).*k\(f\(a\)\).*v ∘ u.*u ∘ v/s)
    assert.doesNotMatch(await read(p), /Injectivity\./)
    await fits(p)
    await p.getByText(/^Compare by elements/).press('Enter')
    await p.getByText(/^Where do the two/).press('Enter')
    assert.match(await read(p), /Injectivity\..*Surjectivity\..*ι ∘/s)
    await follow(p, /return to my comparison/i)
    assert.equal(p.url().split('#')[1], 'proofs')
    assert.match(await note.inputValue(), /target/)
    await fits(p)
  })
}

for (const scripted of [true, false]) {
  test('read I.5.5 cold, then check the direction of the arrows, scripts ' + scripted, async t => {
    const p = await open(t, '#practice', scripted)
    const problem = p.getByRole('region', { name: /final object/i })
    assert.match(await problem.innerText(), /relation.*every.*φ.*ψ/s)
    const note = p.getByRole('textbox', { name: /final objects/i })
    await note.fill('What happens if A is empty?')
    await p.getByText(/^Exercise hint 1/).press('Enter')
    assert.doesNotMatch(await problem.innerText(), /singleton/i)
    await p.getByText(/^Exercise hint 2/).press('Enter')
    await p.getByText(/^Solve I.5.5/).press('Enter')
    assert.match(await problem.innerText(), /singleton.*extra.*identity.*empty/is)
    await fits(p)
    await follow(p, /retry I.5.5/i)
    assert.match(await note.inputValue(), /A is empty/)
    await problem.getByRole('link', {name: /instruction|ticket|gate/i}).press('Enter')
    const gate = p.getByRole('region', {name: /instruction/i})
    const heading = await gate.getByRole('heading').boundingBox()
    assert.ok(heading.y >= 0 && heading.y + heading.height <= 680, 'the prompt must be visible')
    assert.match(await gate.innerText(), /a and b[^.]*North[^.]*c[^.]*South.*one pile.*triangle/s)
    assert.doesNotMatch(await gate.innerText(), /w\(π\(a\)\)/)
    const ticket = gate.getByRole('textbox')
    await ticket.fill('Which destination does a carry?')
    await follow(p, /retry the ticket test/i)
    assert.equal(p.url().split('#')[1], 'ticket')
    assert.match(await ticket.inputValue(), /does a carry/)
    await fits(p)
  })
}

for (const scripted of [true, false]) {
  test('read the ticket example directly from product equations, scripts ' + scripted, async t => {
    const product = await open(t, '#translation', scripted, 'pair-codes')
    const old = product.getByRole('textbox', { name: /arrow back/i })
    await old.fill('Start with an arrow into Q.')
    await product.getByText(/^Compare the two products/).press('Enter')
    const [p] = await Promise.all([product.waitForEvent('popup'), follow(product, /ticket piles/i)])
    await p.waitForLoadState()
    assert.match(p.url(), /set-quotients.html#comparison$/)
    const trial = p.getByRole('textbox', { name: /two proofs/i })
    await trial.fill('Here u comes from an arrow out of Q.')
    const comparison = p.getByRole('region', {name: /open the piles/i})
    assert.doesNotMatch(await comparison.innerText(), /v ∘ u/)
    await p.getByText(/^Compare by arrows/).press('Enter')
    assert.match(await comparison.innerText(), /a and b[^.]*North[^.]*c[^.]*South.*\{a, b\}.*\{c\}/s)
    await fits(p)
    const [dial] = await Promise.all([p.waitForEvent('popup'), follow(p, /product equations/i)])
    await dial.waitForLoadState()
    assert.match(dial.url(), /pair-codes.html#translation$/)
    await dial.close()
    assert.match(await trial.inputValue(), /out of Q/)
    await p.close()
    assert.match(await old.inputValue(), /into Q/)
    assert.match(await read(product), /qᵢ ∘ f = pᵢ/)
  })
}

test('the stamp problem and its repair need no classes or universal properties', async t => {
  const page = await open(t)
  await page.getByText(/^Sources and evidence/).press('Enter')
  const { execFileSync } = require('node:child_process')
  const { fileURLToPath } = require('node:url')
  const link = page.getByRole('link', {name: 'Repair', exact: true})
  const file = fileURLToPath(new URL(await link.getAttribute('href'), page.url()))
  const route = JSON.parse(execFileSync('python3', ['-c', `
import json, sys, yaml
from pathlib import Path
answer = Path(sys.argv[1])
solution = yaml.safe_load(answer.read_text())
def needs(key):
    atom = yaml.safe_load(answer.with_name(key + ".yaml").read_text())
    inputs = {edge["atom"] for edge in atom["requires"]}
    return inputs.union(*(needs(k) for k in inputs if k.startswith("cat.quotients.")))
print(json.dumps(dict(prompt=sorted(needs(solution["solves"])),
                      solution=sorted(needs(solution["id"])),
                      links=[r["target"] for r in solution.get("relations", [])],
                      data=sorted(needs("cat.quotients.data")),
                      later=sorted(needs("cat.quotients.any.witness")))))
`, file], { encoding: 'utf8' }))
  for (const inputs of [route.solution, route.prompt]) {
    assert.ok(inputs.includes('cat.quotients.tickets'))
    assert.ok(inputs.includes('cat.quotients.maps'))
    assert.ok(inputs.includes('cat.quotients.bijection'))
    assert.ok(inputs.includes('cat.quotients.triangle'))
    for (const key of inputs) assert.doesNotMatch(key, /classes|any\.witness|class-law|image-law|initial|category/)
  }
  assert.ok(route.links.includes('cat.quotients.any.witness'))
  assert.ok(route.data.includes('cat.quotients.same'))
  for (const key of ['class-law', 'image-law.proof']) {
    assert.ok(route.later.includes('cat.quotients.' + key))
  }
})

test('the comparison can be read and proved on elements without the gate', async t => {
  const page = await open(t, '#comparison')
  await page.getByText(/^Sources and evidence/).press('Enter')
  const { execFileSync } = require('node:child_process')
  const { fileURLToPath } = require('node:url')
  const linked = async name => {
    const link = page.getByRole('link', {name, exact: true})
    return fileURLToPath(new URL(await link.getAttribute('href'), page.url()))
  }
  const uses = JSON.parse(execFileSync('python3', ['-c', `
import json, sys, yaml
from pathlib import Path
proof, answer = map(Path, sys.argv[1:])
def read(file):
    return yaml.safe_load(file.read_text())
def triangle(file):
    return [edge["capability"] for edge in read(file)["requires"]
            if edge["atom"] == "cat.quotients.triangle"]
statement = proof.with_name(read(proof)["proves"] + ".yaml")
task = answer.with_name(read(answer)["solves"] + ".yaml")
print(json.dumps(dict(statement=triangle(statement), task=triangle(task), proof=triangle(proof))))
`, await linked('Elements'), await linked('Combined solution')], {encoding: 'utf8'}))
  assert.deepEqual(uses, {statement: ['read'], task: ['read'], proof: ['apply']})
})

test('follow each proof to its draft and the public edition without revealing the solution', async t => {
  const p = await open(t, '#practice')
  assert.equal(await find(p, 'initialIso'), false)
  await p.getByText(/^Sources and evidence/).press('Enter')
  const { readFile } = await import('node:fs/promises')
  for (const [label, expected] of [
    ['Triangles and bijections', /A\.p033-036\.bijection/],
    ['Class law', /pilesInitial/], ['Image law', /valuesInitial/],
    ['Arrows', /byArrows/], ['Elements', /byElements/],
    ['Failed triangle', /ticketWitness/], ['Exercise solution', /finalObjects/],
    ['Combined solution', /twoRoutes/], ['Repair', /ticketSolution/],
    ['Exercise map', /A\.xI\.5\.5/], ['Lean source', /theorem initialIso/],
    ['Proof guide', /A\.p061-063/], ['Import checks', /import Arche/]
  ]) {
    const link = p.getByRole('link', {name: label, exact: true})
    const href = await link.getAttribute('href')
    const body = await readFile(new URL(href, p.url()), 'utf8')
    assert.match(body, expected)
  }
  await fits(p)
  await follow(p, /resume I.5.5/i)
  assert.match(p.url(), /#last$/)
  assert.equal(await find(p, 'extra points'), false)
})
