# 怎样编辑和重建这本书

只想读书或做实验，直接到[指南首页](../README.md)下载即可。这个目录供想改一道题、翻译一页或重新排版的读者使用。

## 改一页，先看效果

先取得整份星汉计划仓库，保留目录结构。下面的命令从仓库根目录运行。使用 Python 3.10 或更新版本。生成互动版只用 Python 标准库，运行时无需联网。

```sh
cd four-color/guide/source
python -B -X utf8 build.py
```

用浏览器打开生成的 `build/guide.html`。例如，试着改动 [00.txt](00.txt) 中 `# warm` 下面的一句话，再运行一次，刷新并跳到第 5 页。原先发布的两份书保持不变。再次生成会更新 `build/` 下的同名文件，请把自己的阅读笔记另存到其他位置。

- `build/interactive.zip` 内含同一份 HTML、[阅读说明](阅读说明.txt)和项目的 MIT 许可。
- `build/first-step.svg` 取自第 5 页，增加浅色底，供指南首页使用。
- 读者通过「保存副本」写入的个人笔记不属于书稿。这里的生成器只读取仓库中的源文件。

## 源文件在哪里

| 要改的内容 | 文件 |
| --- | --- |
| 封面后的导读与第一题 | [00.txt](00.txt) |
| 点和度量、地图、换色、回返 | [01.txt](01.txt) · [02.txt](02.txt) · [03.txt](03.txt) · [04.txt](04.txt) |
| 高维读数、双控制、分析工具、研究索引与解答 | [05.txt](05.txt) · [06.txt](06.txt) · [07.txt](07.txt) · [08.txt](08.txt) |
| 章节名、版式与每页字号 | [menu.json](menu.json) · [book.css](book.css) · [sizes.json](sizes.json) |
| 封面和各章插图 | [cover.py](cover.py) · [art.py](art.py) |
| 实验 01 的程序与图 | [eight.html](eight.html) 中的换色规则与 [art.py](art.py) 中的 `demoEight` |
| 实验 02–26 | [上两级目录里的 HTML 文件](../../)，按 [book.py](book.py) 中的 `DEMOORDER` 装入书内 |
| 搜索、实验切换、笔记与复制 | [reader.html](reader.html) · [reader.js](reader.js) |
| 组装、排版、书签与检查 | [book.py](book.py) · [build.py](build.py) · [print_book.py](print_book.py) |

每份文稿用 UTF-8 保存，每行是一段。`# warm 标题` 开始新页，`warm` 是这一页的名字，其他页用 `[[warm]]` 跳到它。`##` 是页内小标题，`>` 引出问题，`=` 单列算式，`|` 开始一行表格。`@warm` 插入同名图，`+eight` 放入实验按钮，`!` 写旁注。`?` 和 `$` 后用同一个名字配对习题和答案。`^` 引入页脚的资料链接。封面和目录用单独的模板。

这版按 100 页编排。修改现有文字时请保留页名与题号。如果增删页面，还要同步调整阅读器页数、文中直接写出的页码和 PDF 页数检查。引用链接固定到书中使用的研究版本。后续实验源码可能变化，重建此版请使用发布此版时的仓库快照。

## 生成并检查 PDF

需要可运行的 Chrome 或 Chromium、能显示简体中文的字体和 [requirements.txt](requirements.txt) 里的三个 Python 包。以下命令接着在本目录运行。请在独立的 Python 环境中安装依赖，把最后的 `chromium` 换成浏览器可执行文件的命令名或完整路径。

```sh
python -m pip install -r requirements.txt
python -B -X utf8 build.py --pdf chromium
```

生成器在临时目录中排版，添加章节和逐页书签，核对页码、可提取文字、图注、表格及链接。通过后，输出为 `build/guide.pdf`。用 `--output` 可以另选生成目录。请保留 Python 的断言检查。

发布时在 Windows 上使用 Python 3.12 和 Chrome 159，正文优先使用微软雅黑。字体、浏览器版本及 PDF 时间戳都可能影响生成结果。若检查失败，先看报出的页码，核对字体、换行及该页的 `sizes.json` 设置。即使文字检查通过，也请查看插图和表格排版。这些检查只针对书稿与阅读功能，数学结论的范围见[研究说明](../../README.md)。

本目录原创书稿与图表、程序分别沿用[项目许可说明](../../../LICENSE-DOCS.md)与 [MIT 许可](../../../LICENSE)。
