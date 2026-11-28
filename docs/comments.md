# ChatComment integration

The optional discussion section uses a separately operated ChatComment service. No administrator token belongs in the site, JavaScript, or browser storage.

Build with two public settings:

```sh
VITE_CHATCOMMENT_API=https://comments.example.com \
VITE_CHATCOMMENT_SITE=research npm run build
```

Omit them to disable the comment section. The API must be an HTTPS origin, without credentials, a path or query string. Register the site's exact frontend origin in ChatComment, explicitly make the site public if guest posting is intended, and retain management credentials on the server only. Default ChatComment moderation and field policy remain server-owned.

Every supported hash route has its own stable path: for example `#/c/coxeter-system?lang=en` uses `/c/coxeter-system`. Language, filters, PDF page position and source line numbers do not create duplicate threads. Script-loading errors show a retry without blocking the article; late script loads cannot mount a route the visitor has already left. The widget supplies Markdown preview, replies, likes and pagination. The editor uses the pinned MIT-licensed ChatComment v0.4.0 frontend in `src/vendor/chatcomment/`, with local English/Chinese UI dictionaries and a local stylesheet. The editor and surrounding discussion follow the active site language. A language-only switch retains the existing form, draft, reply target and loaded comments, and does not refetch the thread. Unknown server error details remain untranslated text after a localized generic message. The backend API, site identity, CSRF flow and server-owned policy are unchanged. The source/version record and MIT license are in the vendor directory; the distribution notice is published at `/vendor/chatcomment/LICENSE.txt`.

Each production build emits `dist/comment-pages.json`. After a successful build and before switching the static release, add these canonical paths through ChatComment's local `Store.allow_pages(site_id, paths)` API or `chatcomment --db DB site allow-page SITE ...`. This is additive: never recreate the site or restore a database to publish new pages. The manifest is bounded by ChatComment's 500-path allowlist. The comment database stays outside the source/static release directory, so static updates and rollbacks do not discard comments. For staging, register the exact staging origin separately and keep acceptance messages distinguishable from visitor content.

`npm run check` includes comment-routing, configuration, stale-navigation and retry tests. The normal GitHub workflow runs the complete build and content/data checks; it does not compile the Lean proof project.
