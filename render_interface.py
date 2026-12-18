# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab"]
# ///
"""Rebuild both follow-up notes from this project root with uv and Tectonic."""
from io import BytesIO
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter

from render import page_marks


def build(source, filename, subject, sections):
    with TemporaryDirectory() as work:
        subprocess.run(
            ["tectonic", source+".tex", "--outdir", work, "--keep-logs"],
            check=True,
        )
        log = (Path(work) / (source+".log")).read_text(errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "undefined references" in line:
                raise RuntimeError(line)
        pdf = PdfReader(BytesIO((Path(work) / (source+".pdf")).read_bytes()))
    writer = PdfWriter()
    for i, (page, title) in enumerate(zip(pdf.pages, sections, strict=True), 1):
        writer.add_page(page).merge_page(page_marks(i, title, len(sections)))
        writer.add_outline_item(title=title, page_number=i - 1)
    writer.add_metadata({
        "/Title": pdf.metadata.title,
        "/Author": pdf.metadata.author,
        "/Subject": subject,
    })
    out = Path("output/pdf") / filename
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("wb") as f:
        writer.write(f)


def main():
    build("Interface", "A43-interface.pdf",
          "Clause (ii) of the Scrooge hypothesis with a large B–C interface",
          ["Equal boundary sizes", "What the cut measures", "A probability bound for squares"])
    build("Clifford", "A43-Clifford.pdf",
          "A fixed positive observable for the joint Clifford hypothesis",
          ["Straight bands", "The purity observable", "Connected regions"])


if __name__ == "__main__":
    main()
