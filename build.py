#!/usr/bin/env python3
"""src/ の 3 ファイルから、単体で動く index.html を組み立てます。"""
from pathlib import Path
root = Path(__file__).resolve().parent
src = root / "src"
html = (src / "template.html").read_text(encoding="utf-8")
html = html.replace("/*__ENGINE__*/", (src / "engine.js").read_text(encoding="utf-8"))
html = html.replace("/*__UI__*/", (src / "ui.js").read_text(encoding="utf-8"))
(root / "index.html").write_text(html, encoding="utf-8")
print("index.html を更新しました")
