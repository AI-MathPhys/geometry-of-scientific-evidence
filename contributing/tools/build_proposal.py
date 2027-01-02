"""Build the printable programme with Python 3.10+ and ReportLab 4."""
from xml.sax.saxutils import escape

from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

from programme import ROOT, authorship_label, catalogue

TARGET = ROOT / "programme/Scientific_Evidence.pdf"
BASE = "https://github.com/AI-MathPhys/geometry-of-scientific-evidence/tree/main/"
INK = "#14354A"
TEAL = "#006E69"
SOFT = "#496276"
LINE = "#CADBDE"
PURPLE = "#694C85"
W, H = A4
LEFT = 49
RIGHT = W - LEFT
WIDTH = RIGHT - LEFT


class Plan:
    def __init__(self):
        TARGET.parent.mkdir(parents=True, exist_ok=True)
        self.pdf = Canvas(str(TARGET), pagesize=A4, invariant=True, pageCompression=1)
        self.pdf.setTitle("The Geometry of Scientific Evidence")
        self.pdf.setAuthor("AI-MathPhys | Research programme")
        self.pdf.setSubject("Working proposal for scientific review")
        self.registry, self.projects = catalogue()
        self.page = 0

    def label(self, x, y, text, size=10, color=INK, face="Helvetica", right=False):
        self.pdf.setFont(face, size)
        self.pdf.setFillColor(HexColor(color))
        draw = self.pdf.drawRightString if right else self.pdf.drawString
        draw(x, H - y, text)

    def rule(self, y, color=LINE):
        self.pdf.setStrokeColor(HexColor(color))
        self.pdf.setLineWidth(0.7)
        self.pdf.line(LEFT, H-y, RIGHT, H-y)

    def begin(self, section, title, lead):
        self.page += 1
        self.pdf.bookmarkPage(str(self.page))
        self.pdf.addOutlineEntry(title, str(self.page))
        self.label(LEFT, 41, "AI-MATHPHYS    /    SCIENTIFIC EVIDENCE", 9, TEAL, "Helvetica-Bold")
        self.label(RIGHT, 41, section.upper(), 9, SOFT, "Helvetica-Bold", True)
        self.rule(54)
        self.y = 79
        self.para(title, 28, 32, 11, INK, "Times-Bold")
        self.para(lead, 15, 20, 21, TEAL, "Times-Italic")

    def end(self, label, path):
        if self.y > 776:
            raise ValueError(f"Page {self.page} ends at {self.y}")
        self.rule(781)
        self.label(LEFT, 802, label, 9, TEAL, "Helvetica-Bold")
        root = BASE.replace("/tree/", "/blob/") if path.split("#", 1)[0].endswith(".md") else BASE
        self.pdf.linkURL(root + path, (LEFT, H-807, LEFT+215, H-788), relative=0)
        self.label(RIGHT, 802, f"WORKING PROPOSAL     /     {self.page:02d}", 9, SOFT,
                   "Helvetica", True)
        self.pdf.showPage()

    def para(self, text, size=11.4, leading=16, gap=11, color=INK, face="Helvetica",
             indent=0):
        paragraph = Paragraph(text, ParagraphStyle(
            "body", fontName=face, fontSize=size, leading=leading,
            textColor=HexColor(color)))
        _, height = paragraph.wrap(WIDTH - indent, H)
        paragraph.drawOn(self.pdf, LEFT + indent, H - self.y - height)
        self.y += height + gap

    def heading(self, title):
        self.y += 6
        self.para(title, 15, 19, 5, INK, "Helvetica-Bold")

    def study(self, key, summary):
        record = self.projects[key]
        self.rule(self.y)
        self.y += 10
        self.label(LEFT, self.y + 10, key, 9.1, TEAL, "Helvetica-Bold")
        start = self.y
        self.para(escape(record["title"]), 12, 15, 4, INK, "Helvetica-Bold", 82)
        self.pdf.linkURL(BASE + record["path"], (LEFT, H-self.y, RIGHT, H-start))
        self.para(summary, 10.7, 14.5, 13, SOFT, indent=82)

    def regions(self):
        """Plot gains on a common scale, from -60 to 20 points on each axis."""
        top = self.y
        x0, y0 = LEFT + 140, top + 40

        def pos(x, y):
            return x0 + 2*x, H - y0 + 2*y

        def region(coords, fill):
            area = self.pdf.beginPath()
            area.moveTo(*pos(*coords[0]))
            for pt in coords[1:]:
                area.lineTo(*pos(*pt))
            area.close()
            self.pdf.setFillColor(HexColor(fill))
            self.pdf.drawPath(area, stroke=0, fill=1)

        region([(-60, -60), (0, -60), (0, 0), (-60, 0)], "#F0EDF5")
        region([(0, -60), (20, -60), (20, 20), (0, 0)], "#DFEFED")
        region([(-60, 0), (0, 0), (20, 20), (-60, 20)], "#E0ECF3")
        self.pdf.setStrokeColor(HexColor("#8298A4"))
        for a, b in [((-60, 0), (20, 0)), ((0, -60), (0, 20)), ((0, 0), (20, 20))]:
            self.pdf.line(*pos(*a), *pos(*b))
        for v in (-60, 0, 20):
            self.label(x0 + 2*v - 4, top + 173, str(v), 8, SOFT)
            self.label(LEFT + 16, y0 - 2*v + 3, str(v), 8, SOFT, right=True)
        self.label(LEFT + 74, top + 187, "Gain from following", 9, SOFT)
        self.label(LEFT + 210, top + 11, "Vertical axis  /  Gain from reversing", 10, SOFT)
        for i, (x, y, name, color, plan) in enumerate([
            (-50, 10, "Reversed", INK, "Reverse"),
            (-20, -20, "Unrelated", PURPLE, "Skip"),
            (10, -50, "Direct", TEAL, "Follow"),
        ]):
            px, py = pos(x, y)
            self.pdf.setFillColor(HexColor(color))
            self.pdf.circle(px, py, 8, stroke=0, fill=1)
            self.label(px - 3, H - py + 3, str(i+1), 9, "#FFFFFF", "Helvetica-Bold")
            yrow = top + 41 + 50*i
            self.label(LEFT+210, yrow, f"{i+1}    {name} world", 12, color, "Helvetica-Bold")
            self.label(LEFT+210, yrow+16, f"Gains ({x:+}, {y:+})     /     {plan}", 10.5, SOFT)
        self.y = top + 204

    def grid(self, rows, widths):
        top = self.y
        for i, row in enumerate(rows):
            x = LEFT
            if i == 0:
                self.pdf.setFillColor(HexColor("#E6F2F0"))
                self.pdf.rect(x, H-top-28, WIDTH, 28, stroke=0, fill=1)
            for text, width in zip(row, widths):
                emph = text.startswith("*") or i == 0
                face = "Helvetica-Bold" if emph else "Helvetica"
                if self.pdf.stringWidth(text.lstrip("*"), face, 10.6) > width - 8:
                    raise ValueError(f"Column too narrow: {text}")
                self.label(x+6, top+18, text.lstrip("*"), 10.6, TEAL if emph else INK, face)
                x += width
            top += 28
            self.rule(top)
        self.y = top + 14


def build():
    p = Plan()
    p.begin("01   /   Research programme", "The Geometry of Scientific Evidence",
            "From local predictions to experiments, decisions and discovery")
    p.para("A laboratory knows how often its warning light comes on and how often a device "
           "fails. A change of software has broken the link between the two lists. Should "
           "the laboratory pay to check the light on its next device?")
    p.para("The light is on half the time. The failure rate is 60%. A correct prediction "
           "earns 100 points, an error earns zero and one reading costs 10. All three worlds "
           "fit the surviving records. The columns on the right give expected net points.")
    p.grid([
        ("World", "Failure, off / on", "Skip", "Follow", "Reverse"),
        ("Direct", "30% / 90%", "60", "*70", "10"),
        ("Unrelated", "60% / 60%", "*60", "40", "40"),
        ("Reversed", "90% / 30%", "60", "10", "*70"),
    ], [112, 135, 79, 83, 88])
    p.para("Skipping means always predicting failure. Following means predicting failure when "
           "the light is on. The first and third worlds agree on the price worth paying, "
           "but disagree about how to use the answer. Above 20 points all three skip.")
    p.heading("A question about the evidence itself")
    p.para("Which distinctions must survive when measurements become a model, and when "
           "that model guides a later experiment? Find worlds that agree on the evidence, "
           "locate the plans on which they disagree and price a test that separates them.")
    p.heading("A fixed audit that resolves this example")
    p.para("Unpaired observations from independent devices have identical laws in all three "
           "worlds. Take 35 new linked pairs instead. Count the cases where the light agrees "
           "with failure. Follow for 24 or more, reverse for 11 or fewer and skip otherwise. "
           "The largest of the three exact binomial error probabilities rounds to 4.096%.")
    p.para("This bound applies at price 10 in the specified family. The audit is a separate "
           "upfront expense. The calculation does not establish a minimum sample size.",
           10, 14, 0, SOFT)
    p.end("GSE-FND-001  /  Exact example and proof", p.projects["GSE-FND-001"]["path"])

    p.begin("02   /   Foundations", "The geometry of a choice",
            "A scientist may know which plan is better without knowing the value of either plan.")
    p.para("Fix a question and a budget. Each plan specifies what to measure, how to "
           "respond and when to stop. In each plausible world, compare all plans with a "
           "common reference. Keep the differences together.")
    p.heading("Three worlds in two dimensions")
    p.para("At price 10, compare each paid plan with skipping. Positive gains beat skipping.")
    p.regions()
    p.para("The zero lines mark ties with skipping. The diagonal marks a tie between the "
           "two paid plans. A higher price shifts every point down and to the left.")

    p.heading("GSE-FND-003   /   From prediction to scientific evidence")
    p.para("Grand Tensor Theory compares histories by their observable futures. Pay one unit "
           "if a specified event occurs and zero otherwise. Against a zero-payoff reference "
           "at no cost, the expected difference equals the event probability. Preserving "
           "every such comparison recovers predictive equivalence for the same experiment "
           "menu. A four-sensor example shows how adapting the next measurement "
           "changes the cost of forgetting a distinction between histories.")
    p.heading("The first investigation")
    p.para("Compare checks guided by internal inconsistency with checks guided by the gap "
           "between the leading plans. Hold the validation rule fixed. A coherent error "
           "near the decision boundary can be more costly than a large inconsistency elsewhere.")
    p.end("Read the new foundations draft", p.projects["GSE-FND-003"]["path"])

    p.begin("03   /   Measurement and coherence", "What do the predictions mean?",
            "An extra observation is useful only to the extent that it can change a decision "
            "or justify a stronger claim.")
    p.para("LogiCA keeps the native token predictions available for comparison. POMA extends "
           "the analysis to structured measurements. The same prediction can now be examined "
           "as a conditional probability, as a response to context and as advice about which "
           "test to purchase. Each use requires its own checks.")
    p.study("GSE-OBS-001", "Calibrated-LogiCA and Mixed-Measure MLM motivate three separate "
            "changes. Transform the units, change the reference population, then change "
            "the dependence between observations. Determine when linked records are essential.")
    p.study("GSE-OBS-002", "Use Node-LogiCA to compare graph information with the simple fact "
            "that a graph exists. Match the cases. Include a pooled graph, shuffled node "
            "correspondence and a fallback for missing graphs. Charge for acquisition.")
    p.study("GSE-COH-001", "Hodge-MLM detects disagreement around loops of conditional odds. "
            "A sparse audit can miss loops around holes in the support. Ask which unqueried "
            "edges can change the specified comparison.")
    p.study("GSE-COH-002", "LogiCA-Indel assigns scores to variable-length edits. Separate "
            "different placements of the same edit from paths with different intermediate "
            "strings. Test reverse edges before testing loops.")
    p.heading("A limit of internal checks")
    p.para("Two directional conditional tables can belong to the same joint distribution "
           "and both be wrong about the population. An independent sample is needed to "
           "detect a shared error. Conversely, a model may fail a loop check on a part of "
           "the space that no affordable decision visits.")
    p.end("Open the paper catalogue", "papers")

    p.begin("04   /   Time and intervention", "Which histories matter?",
            "Order dependence can reveal a contradiction in a static model or genuine "
            "information in a dynamical one.")
    p.study("GSE-COH-003", "Diff-LogiCA conditions predictions at different levels of noise. "
            "ClockCert studies discrete diffusion with a clock history and statistical "
            "checks. Ask whether an event record changes the best available decision.")
    p.para("Take a fair hidden bit. With probability one half an event replaces it with a "
           "fresh fair bit or, in a second channel, displays a mask. A correct answer pays "
           "one, a wrong answer zero and abstaining pays three quarters.")
    p.grid([
        ("Channel", "Output only", "Event also known", "Gain"),
        ("Replacement", "3/4", "7/8", "*1/8"),
        ("Absorbing mask", "7/8", "7/8", "0"),
    ], [143, 112, 151, 91])
    p.para("Replacement can leave the displayed bit unchanged. Seeing the event lets the "
           "observer abstain after a redraw. A mask already announces the event. With "
           "guesses alone, this example gives zero gain in both channels.")
    p.study("GSE-IDN-001", "Causal-TIN and MemDyn motivate a test with systems that "
            "fit identical observations. Restrict the permitted inputs. Can the scientist "
            "choose a useful action without identifying the whole interaction graph?")
    p.study("GSE-IDN-002", "Differentiable Renewal Networks separate preservation of a trajectory "
            "from preservation of its parameter derivatives. Vary the observation grid "
            "and compare designs for forecasting, sensitivity and action selection.")
    p.heading("A distinction to preserve")
    p.para("A denoiser can be evaluated at any noise level. A statistical test valid under "
           "optional stopping needs a separate proof. Specify the target, observed history "
           "and risk budget before extending the finite clock illustration.")
    p.end("Reproduce the one-event calculation", p.projects["GSE-COH-003"]["path"] + "/verification")

    p.begin("05   /   Experimental design", "Which experiment should come next?",
            "The six original Bayesian studies follow a decision from the first affordable "
            "test to the next scientific question.")
    p.study("BED-001", "Preprint and code. When several search paths lead to the same "
            "endpoint, test whether a first action can be justified while the winning "
            "endpoint remains uncertain.")
    p.study("BED-002", "Unified candidate. Compare reusing a question with refitting its "
            "decision rules or redesigning the question. Savings at matched accuracy "
            "remain unresolved in the image and activity studies.")
    p.study("BED-003", "Working draft. Competing models can fit all the observations "
            "with a fan switched off. Could an omitted interaction change which control "
            "is best? Test the rival predictions with independent evidence.")
    p.study("BED-004", "Working draft. Two controllers may rarely disagree, yet those "
            "cases can determine which wins. Count the cost of reaching, replaying "
            "and checking each relevant history.")
    p.study("BED-005", "Proposal. Freeze an archive before revealing the next question. "
            "Compare how many fresh measurements different records save after drift "
            "at equal storage and error budgets.")
    p.study("BED-006", "Proposal. Predict which questions are worth answering. Evaluate "
            "the proposals with independent executors and hidden future tasks. "
            "Charge for auditing questions the system rejected.")
    p.para("The thermal chamber connects these studies. Its sensor-bias example remains "
           "a useful calibration test. The current BED-002 manuscript asks a separate "
           "question about selective purchases.", 10.4, 14, 0, SOFT)
    p.end("Open the experimental design series", "papers/BED-experimental-design")

    p.begin("06   /   Evidence over time", "What should the next scientist inherit?",
            "An archive that preserves a winning choice can still lose the evidence "
            "needed to defend it after a change of objective.")
    p.study("GSE-TRN-001", "Phenotype-LogiCA and AbRank compare outcomes and measurement "
            "protocols. BindMode asks what changes when a new population also has different "
            "measurements. Which rankings survive each change?")
    p.heading("A change of objective")
    p.para("Two records score 0.8 and 0.6 on a first property. They score 0.2 and 0.9 "
           "on a second. A weighted average favours the first record only when the first "
           "property carries more than seven ninths of the weight. A ranking on the first "
           "property cannot reveal that threshold. A change of units alone would preserve "
           "the order if the transformation were strictly increasing.")
    p.heading("Order of work")
    p.para("<b>1. Check the finite cases.</b> Reproduce the linked-record and clock "
           "calculations. Find a setting where the simplest rule wins. Separate the "
           "quality of model advice from the validity of the final test.")
    p.para("<b>2. Compare at equal risk and completion.</b> Use the thermal chamber "
           "to vary instrument bias and omitted dynamics independently. Report the "
           "cost of every attempted measurement, failed run and reset.")
    p.para("<b>3. Test transfer.</b> Freeze the archive, models and evaluation rules "
           "before revealing future questions. Keep linked observations in the same "
           "split. Report missing outcomes and label retrospective evidence explicitly.")
    p.heading("Status and review")
    p.para("One ID follows each work across versions and series. Earlier papers "
           "retain their authorship and release history. The finite "
           "examples are illustrations. New empirical and theoretical claims require "
           "study-specific evidence and human review before release.")
    p.para("AI-assisted programme draft prepared with Codex. The repository records "
           "the original sources, limitations and pending manuscript reviews.",
           10, 14, 0, SOFT)
    p.end("Read the source map and prior work", "programme/sources/README.md")

    p.begin("07   /   Extensions of DAG-Cert", "What can a search establish?",
            "A scientist can pay to open a branch, to measure an outcome or to compute "
            "a better bound from existing observations. When does each expense matter?")
    p.study("BED-007", "An inspection reveals whether a box is marked. A repeatable "
            "signal says how likely it is that marks exist. In a two-type example the "
            "proposed design mixes both operations and predicts a one-third cost saving. "
            "Can any adaptive strategy do better at high confidence?")
    p.study("GSE-IDN-008", "A first action retains two outcomes with opposite hidden "
            "effects. Neither effect can be measured. Together the outcomes may protect "
            "the action against every hidden value. At a boundary, even a safe action "
            "can be almost impossible to certify in finite time.")
    p.study("BED-008", "One average cannot establish a ten percent risk threshold in a "
            "Gaussian example. Two group averages can. Test whether that compression "
            "continues to help when the observations are correlated and computation "
            "competes with another measurement.")
    p.heading("What happened in the archive?")
    p.para("In the extended study, four and six individual policies led to identical "
           "measurement counts in 500 paired runs. Their reported probabilities at "
           "stopping differed in 56 pairs. These runs motivate the grouped comparison.")
    p.grid([["Archived method", "Mean readings", "Completed", "Integration time"],
            ["Scalar tails", "23.418", "498 / 500", "0 s recorded"],
            ["Two policies", "21.960", "498 / 500", "0.018 s"],
            ["Four policies", "21.772", "498 / 500", "0.387 s"],
            ["Six policies", "21.772", "498 / 500", "0.564 s"]], [151, 115, 103, WIDTH-369])
    p.para("DAG-Cert v2.0.2, experiment v36. Times are means per run. The three "
           "proposals are unverified. Open a title for its proof obligations and tests.",
           10, 14, 0, SOFT)
    p.end("Compare the Zenodo and arXiv results", "programme/research-notes/dag-cert/README.md")

    p.begin("08   /   Catalogue", "Papers by research series",
            "Select an ID for the record, a title for the text or TeX for the source. "
            "Human-verified applies only to the linked public preprint.")
    source_x = LEFT + 297
    status_x = source_x + 34
    for x, label in [(LEFT, "PAPER ID"), (LEFT + 83, "WORK"),
                     (source_x, "TEX"), (status_x, "STATUS")]:
        p.label(x, p.y, label, 9, SOFT, "Helvetica-Bold")
    p.label(RIGHT, p.y, "VERIFICATION", 9, SOFT, "Helvetica-Bold", True)
    group = None
    for key, row in p.projects.items():
        if row["series"] != group:
            group = row["series"]
            p.y += 7
            p.rule(p.y)
        p.y += 15.7
        p.label(LEFT, p.y, key, 9.3, TEAL, "Helvetica-Bold")
        p.label(LEFT + 83, p.y, row["name"], 9.4, INK)
        p.label(status_x, p.y, row["status"], 9, SOFT)
        verified = row["verification"] == "human-verified"
        p.label(RIGHT, p.y, "Human-verified" if verified else "Unverified", 9,
                TEAL if verified else SOFT, "Helvetica-Bold" if verified else "Helvetica", True)
        if verified:
            p.pdf.linkURL(row["preprint_url"], (RIGHT-74, H-p.y-3, RIGHT, H-p.y+11))
        url = BASE + row["path"]
        p.pdf.linkURL(url, (LEFT, H-p.y-3, LEFT+80, H-p.y+11))
        if row.get("document"):
            url = url.replace("/tree/", "/blob/") + "/" + row["document"]
        p.pdf.linkURL(url, (LEFT+80, H-p.y-3, source_x-5, H-p.y+11))
        if row.get("latex"):
            p.label(source_x, p.y, "TeX", 9.3, TEAL, "Helvetica-Bold")
            tex = BASE.replace("/tree/", "/blob/") + row["path"] + "/" + row["latex"]
            p.pdf.linkURL(tex, (source_x-3, H-p.y-3, source_x+32, H-p.y+11))
    p.end("Read the full titles and publication records", "papers")

    p.begin("09   /   Publication plans", "Authorship and target venues",
            "Open a paper for the full byline and the case for a conference or journal. "
            "An asterisk marks disclosed AI assistance.")
    author_x = LEFT + 283
    for x, label in [(LEFT, "PAPER ID"), (LEFT + 83, "WORK"), (author_x, "AUTHORSHIP")]:
        p.label(x, p.y, label, 9, SOFT, "Helvetica-Bold")
    p.label(RIGHT, p.y, "TARGET VENUE", 9, SOFT, "Helvetica-Bold", True)
    group = None
    for key, row in p.projects.items():
        if row["series"] != group:
            group = row["series"]
            p.y += 7
            p.rule(p.y)
        p.y += 15.3
        credit = authorship_label(row, print_view=True)
        if row.get("ai_assisted"):
            credit += " *"
        venue = p.registry["venues"][row["target_venue"]]
        p.label(LEFT, p.y, key, 9.3, TEAL, "Helvetica-Bold")
        p.label(LEFT + 83, p.y, row["name"], 9.2, INK)
        p.label(author_x, p.y, credit, 8.8, SOFT)
        p.label(RIGHT, p.y, venue["short"], 8.8, TEAL, "Helvetica-Bold", True)
        start = RIGHT - p.pdf.stringWidth(venue["short"], "Helvetica-Bold", 8.8)
        if (author_x + p.pdf.stringWidth(credit, "Helvetica", 8.8) + 4 > start or
                LEFT + 83 + p.pdf.stringWidth(row["name"], "Helvetica", 9.2) + 4 > author_x):
            raise ValueError(f"Publication row too wide for {key}")
        p.pdf.linkURL(BASE + row["path"], (LEFT, H-p.y-3, start-3, H-p.y+11))
        p.pdf.linkURL(venue["url"], (start, H-p.y-3, RIGHT, H-p.y+11))
    p.y += 12
    p.para("Proposal credits apply only to the original plan. AI planned means AI-led drafting is proposed.",
           9.4, 12, 0, SOFT)
    p.end("Browse recommendations by venue", "contributing/PUBLICATION_GUIDE.md#publication-venues")
    p.pdf.save()


if __name__ == "__main__":
    build()
