import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

let fixtureId = 0;
async function fixture({search = '', saved = null, storageBlocked = false} = {}) {
  const writes = [], events = [];
  globalThis.location = {search};
  globalThis.localStorage = {
    getItem() { if (storageBlocked) throw Error('storage blocked'); return saved; },
    setItem(key, value) { writes.push([key, value]); },
  };
  globalThis.document = {documentElement: {lang: ''}, dispatchEvent(event) { events.push(event.type); }};
  const module = await import(new URL('../src/i18n.js?test=' + ++fixtureId, import.meta.url));
  return {module, writes, events};
}

test('a new visitor starts in English', async () => {
  const {module} = await fixture();
  assert.equal(module.lang, 'en');
  assert.equal(module.tr('中文', 'English'), 'English');
  module.applyLang();
  assert.equal(document.documentElement.lang, 'en');
});

test('explicit language URLs override saved preferences without changing them', async () => {
  for (const [query, saved, expected] of [['zh', 'en', 'zh'], ['en', 'zh', 'en']]) {
    const {module, writes} = await fixture({search: '?lang=' + query, saved});
    assert.equal(module.lang, expected);
    assert.deepEqual(writes, []);
  }
});

test('a saved Chinese choice is retained and invalid URL choices do not override it', async () => {
  assert.equal((await fixture({saved: 'zh'})).module.lang, 'zh');
  assert.equal((await fixture({search: '?lang=other', saved: 'zh'})).module.lang, 'zh');
});

test('blocked storage still permits English fallback and explicit Chinese', async () => {
  assert.equal((await fixture({storageBlocked: true})).module.lang, 'en');
  assert.equal((await fixture({search: '?lang=zh', storageBlocked: true})).module.lang, 'zh');
});

test('switching languages persists the active choice and notifies the interface', async () => {
  const {module, writes, events} = await fixture();
  module.setLang('zh');
  assert.equal(module.lang, 'zh');
  assert.equal(document.documentElement.lang, 'zh-CN');
  module.setLang('en');
  assert.deepEqual(writes, [['site-lang', 'zh'], ['site-lang', 'en']]);
  assert.deepEqual(events, ['site-lang-change', 'site-lang-change']);
  assert.equal(document.documentElement.lang, 'en');
});

test('the initial document is English and links to this project repository and canonical site', () => {
  const html = fs.readFileSync(new URL('../index.html', import.meta.url), 'utf8');
  assert.match(html, /<html lang="en">/);
  assert.match(html, /<strong>Lusztig's a-function<\/strong>/);
  assert.match(html, /href="https:\/\/github\.com\/OmniCAS\/lusztig-a-function"/);
  assert.match(html, /rel="canonical" href="https:\/\/lusztig-a\.lookeng\.cn\/"/);
});
