"""Match the reference catalogue to Lean declarations and their theorem dependencies.

Run after ProjectAxioms.lean. With --statements, ask Lean to print the actual
types, including the hypotheses supplied by surrounding sections.
This tests the entry format, coverage and identity of names. A bibliographic implication
must still be checked mathematically against the cited source.
"""
import argparse
import csv
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOGUE = ROOT / "External/admissions.md"
if not CATALOGUE.exists():
    CATALOGUE = ROOT.parent / "docs/knowledge/paper/admissions.md"
REPORT = ROOT / "verification"
RESULTS = {
    "Theorem 1.1": "Upq.theorem11",
    "Theorem 1.3": "Upq.theorem13",
    "Corollary 1.4": "Upq.corollary14",
}
UNCONDITIONAL = [
    "Upq.Angular.Space.External.simple",
    "Upq.Angular.Space.External.highestLine",
    "Upq.Angular.Space.External.highestCopy",
    "Upq.Angular.Space.External.complete",
    "Upq.Angular.Space.External.dominance",
    "Upq.Angular.Space.External.pieri",
    "Upq.Angular.Space.External.permutation",
    "Upq.External.hcDifferential",
    "Upq.External.compactResolution",
    "Upq.External.compactPieri",
    "Upq.External.highestHom",
    "Upq.External.lowerCopy",
    "Upq.External.cartanProduct",
    "Upq.External.tensorWeyl",
    "Upq.External.integrateLower",
    "Upq.External.inducedMultiplicity",
    "Upq.Invariant.schur_weyl",
    "Upq.External.traceGenerators", "Upq.External.traceTheorem",
    "Upq.External.contractionGenerators", "Upq.External.vectorCovectors",
    "Upq.UnitaryPair.Flag.lowest_iff",
    "Upq.Aq.BlockInduction.dominates", "Upq.Aq.Blocks.centered_of_lowest",
    "Upq.Aq.Nest.Compatible.comparison",
    "Upq.Aq.Nest.Compatible.concentrated",
    "Upq.Aq.External.inductionInStages",
    "Upq.Aq.Rectangular.cauchy", "Upq.Aq.Rectangular.cauchy_product",
    "Upq.CompactCharacter.weyl", "Upq.CompactCharacter.levi_denominator",
    "Upq.Aq.Pf.Refine.dual_weyl", "Upq.Aq.Pf.Refine.weyl_basis",
    "Upq.Aq.Pf.Refine.rootPartition_stable", "Upq.Aq.Pf.Refine.FiniteBlattner.formula",
    "Upq.Aq.Pf.WeylTensor.euler_exact",
    "Upq.Aq.Pf.WeylTensor.euler_extension",
    "Upq.Aq.Pf.WeylTensor.induction_bound",
    "Upq.Aq.Pf.WeylTensor.Constituents.unique",
    "Upq.Aq.Pf.Matching.induced",
    "Upq.Aq.Pf.WeylTensor.invariant_inducing",
    "Upq.Aq.Pf.WeylTensor.regular_span",
    "Upq.Aq.Pf.WeylTensor.basis_representation",
    "Upq.Aq.Pf.WeylTensor.EulerOperation.spectrum",
    "Upq.Aq.Pf.Isotropic.PrincipalSeries.induction",
    "Upq.Aq.Blocks.three_restrictions",
    "Upq.Aq.Blocks.parameter_iff",
    "Upq.Aq.BlockInduction.necessary",
    "Upq.Aq.Vogan.Data.Row.bound",
    "Upq.Aq.Vogan.Data.Standard.cost_le",
    "Upq.Aq.Vogan.Data.Standard.series_cost",
    "Upq.Aq.Vogan.Data.Standard.lowest",
    "Upq.Aq.Vogan.Data.central_coefficient",
    "Upq.Aq.Vogan.Data.Principal.central",
    "Upq.Aq.Vogan.Data.Standard.series_character",
    "Upq.Aq.Vogan.Data.Standard.negative_character",
    "Upq.Aq.Vogan.Data.Cartan.quasisplit",
    "Upq.Aq.Vogan.Data.CompactRows.Fine.characters",
    "Upq.Aq.Vogan.Data.Extends.series",
    "Upq.Aq.Vogan.Data.CompactRows.Fine.standard",
    "Upq.Aq.Highest.of_relation",
    "Upq.Aq.Highest.intertwiner",
    "Upq.Aq.Highest.rational",
    "Upq.Aq.Parabolic.in_highest_degree",
    "Upq.Aq.Parabolic.compactVolume",
    "Upq.Aq.Parabolic.compact_plus_noncompact",
    "Upq.Aq.Parabolic.grading_scalar",
    "Upq.Aq.Parabolic.central_degree",
    "Upq.Aq.Parabolic.extremal",
    "Upq.Aq.Parabolic.occurrence",
    "Upq.Aq.Parabolic.triangular_spans",
    "Upq.Aq.Rows.reordered_highest",
    "Upq.Aq.Blocks.Factors.Shifted.order",
    "Upq.Aq.Blocks.Factors.OrderedShift.highest",
    "Upq.Aq.Blocks.Factors.Shifted.occurs",
    "Upq.Aq.Vogan.Data.Standard.axes",
    "Upq.Aq.Vogan.Data.Standard.residual",
    "Upq.Aq.Vogan.Data.Standard.dominant",
    "Upq.Aq.Vogan.Data.same_cell",
    "Upq.Aq.Vogan.Data.Standard.refinement",
    "Upq.Aq.Vogan.Data.Standard.coordinates",
    "Upq.Aq.Vogan.Data.Standard.match_parameter",
    "Upq.Aq.Vogan.Data.trace_shift",
    "Upq.Aq.Vogan.Data.fine_weights",
    "Upq.Aq.Vogan.Data.restriction",
    "Upq.Aq.Blocks.Factors.positive",
    "Upq.Aq.Blocks.Factors.restricted",
    "Upq.Aq.Blocks.Factors.shifted",
    "Upq.Aq.Blocks.Factors.Full.highest",
    "Upq.Aq.Pf.derived_mono",
    "Upq.Aq.Parabolic.exact_maps",
    "Upq.Aq.Parabolic.subquotient",
    "Upq.Aq.Pf.Series.in_both",
    "Upq.Aq.Vogan.Data.degree_add",
    "Upq.Aq.Operators.tensor_exact",
    "Upq.Aq.Blocks.Factors.tensor_simple",
    "Upq.Aq.Blocks.Factors.tensor_length",
    "Upq.Aq.Blocks.Factors.Product.character",
    "Upq.Aq.Blocks.Factors.WeaklyGood.subquotient",
    "Upq.Aq.Vogan.Data.refined_trace",
    "Upq.Aq.Vogan.Data.adjusted_eq",
    "Upq.Aq.Vogan.Data.adjusted_pair",
    "Upq.Aq.Vogan.Data.Standard.inner_order",
    "Upq.Aq.Vogan.Data.Standard.adjusted_fixed",
    "Upq.Aq.Vogan.Data.Standard.refined_degree",
    "Upq.Aq.Vogan.Data.Matches.comparison",
    "Upq.Aq.Vogan.Data.Standard.valid",
    "Upq.Aq.Vogan.Data.Standard.weight_eq",
    "Upq.Aq.Vogan.Data.Standard.line_iff",
    "Upq.Aq.Vogan.Data.Standard.selects_iff",
    "Upq.Aq.Vogan.Data.recover",
    "Upq.Aq.Vogan.Data.negative_spectrum",
    "Upq.Aq.Vogan.Data.restrict_character",
    "Upq.Aq.Vogan.Data.Principal.scalar",
    "Upq.Aq.BlockInduction.inflation_iso",
    "Upq.Aq.BlockInduction.middle",
    "Upq.Aq.Pf.Composition.euler",
    "Upq.Aq.Pf.EulerClass.subquotient_iff",
    "Upq.Aq.Vogan.Data.prescribed",
    "Upq.Aq.Blocks.Factors.subquotient",
    "Upq.RealCoroot.root",
    "Upq.RealCoroot.pairing",
    "Upq.RealCoroot.sign",
    "Upq.RealCoroot.regular_iff",
    "Upq.Decomposition.induce",
    "Upq.WeakStandards.compact",
    "Upq.WeakStandards.nonzero",
    "Upq.WeakStandards.langlands",
    "Upq.WeakStandards.schmid",
    "Upq.Cartan.rotations_compact",
    "Upq.Cartan.probability_symmetric",
    "Upq.Cartan.hyperbolic_mul",
    "Upq.Cartan.cartan_conjugate",
    "Upq.Cartan.cartan_inv",
    "Upq.Cartan.continuous_cartan",
    "Upq.Cartan.preserve_radial",
    "Upq.Cartan.polar_inverse",
    "Upq.Cartan.det_derivative",
    "Upq.Cartan.Tangent.correction",
    "Upq.Oscillator.Grid.covariant",
    "Upq.Oscillator.Grid.Covariant.zero",
    "Upq.Oscillator.Grid.SmoothAt.derived",
    "Upq.Oscillator.Grid.vac_sum",
    "Upq.Oscillator.Joint.Polynomial.invariant",
    "Upq.Oscillator.Joint.Polynomial.derivative",
    "Upq.Oscillator.Joint.Polynomial.infinitesimal",
    "Upq.UnitaryPair.generated_of_finite",
    "Upq.UnitaryPair.admissible_of_highest",
    "Upq.Oscillator.Stage.Actions.eval_total",
    "Upq.Oscillator.Stage.Actions.admissible",
    "Upq.Oscillator.Stage.Actions.howe",
    "Upq.Oscillator.Stage.Actions.finite_generation",
    "Upq.Oscillator.Joint.Polynomial.generatesSource",
    "Upq.Oscillator.Realization.harishChandra",
    "Upq.Oscillator.Grid.adjoint_X",
    "Upq.Oscillator.Grid.harmonic_degree",
    "Upq.Oscillator.Grid.mixed_zero",
    "Upq.Oscillator.Grid.generate",
    "Upq.Oscillator.Joint.Polynomial.generated",
    "Upq.Oscillator.Joint.Polynomial.source_generation",
    "Upq.Oscillator.Realization.generation",
    "Upq.Aq.DetPower.line_hc",
    "Upq.Aq.DetPower.entry_line",
    "Upq.Aq.DetPower.line_spectrum",
    "Upq.Aq.Blocks.determinant_unique",
    "Upq.Oscillator.uniform_seminorm",
    "Upq.Oscillator.Globalization.growth",
    "Upq.Oscillator.Globalization.derivative",
    "Upq.Cartan.kernel_inverse",
    "Upq.Cartan.continuous_kernel",
    "Upq.Cartan.correction_inverse",
    "Upq.Oscillator.Grid.continuous_form",
    "Upq.Oscillator.Grid.symmetry_form",
    "Upq.Oscillator.Grid.col_counts",
    "Upq.Oscillator.Tensor.product_derivative",
    "Upq.Oscillator.Tensor.product_adjoint",
    "Upq.Oscillator.Joint.Polynomial.bargmann",
    "Upq.Oscillator.Gaussian.recurrence",
    "Upq.Oscillator.Gaussian.diagonal",
    "Upq.Oscillator.Gaussian.off_diagonal",
    "Upq.Oscillator.Gaussian.bound",
    "Upq.Oscillator.Grid.estimate_product",
    "Upq.Oscillator.Grid.extend_product",
    "Upq.Oscillator.Stage.Coordinates.Bargmann.factors",
    "Upq.Cartan.upper_lower",
    "Upq.Cartan.graph_unitary",
    "Upq.Cartan.kernel_unitary",
    "Upq.Cartan.Lift.cancel",
    "Upq.Cartan.correction_integral",
    "Upq.Cartan.correction_pair",
    "Upq.Angular.complexCharacter_injective",
    "Upq.Angular.split_value",
    "Upq.Angular.compact_value",
    "Upq.Aq.Blocks.Lowest.injective",
    "Upq.Aq.Blocks.Residual.blocks",
    "Upq.Aq.Blocks.characters_iff",
    "Upq.Aq.Blocks.langlands_iff",
    "Upq.Aq.Blocks.langlands_orientations",
    "Upq.Aq.Pf.Isotropic.Fibre.complex_characters",
    "Upq.Aq.Pf.Isotropic.Fibre.differential_principal",
    "Upq.FactorEvaluation.injective",
    "Upq.Aq.Blocks.Multiplicity.faithful",
    "Upq.Aq.Blocks.Multiplicity.onto",
    "Upq.Aq.Blocks.Contains.tensor",
    "Upq.WeakStandards.minimal",
    "Upq.Aq.Pf.Isotropic.hc_image",
    "Upq.Aq.Pf.Isotropic.hc_tensor",
    "Upq.Aq.Pf.Isotropic.InitialLines.exists_line",
    "Upq.Aq.Pf.Isotropic.InitialLines.translate",
    "Upq.Aq.Pf.Isotropic.InitialLines.step_action",
    "Upq.Aq.Pf.Isotropic.InitialLines.descend",
    "Upq.Aq.Pf.Isotropic.InitialLines.staircase",
    "Upq.Aq.Pf.Isotropic.InitialLines.lift",
    "Upq.Aq.Pf.Isotropic.InitialLines.realize",
    "Upq.Aq.Blocks.Inner.contents",
    "Upq.Aq.Blocks.Inner.bottom",
    "Upq.Aq.Blocks.residual_zero",
    "Upq.Aq.Blocks.trivial_residual",
    "Upq.Aq.Pf.Isotropic.Induced.reindex",
    "Upq.Aq.Pf.Isotropic.average_action",
    "Upq.Aq.Pf.Isotropic.opposite",
    "Upq.Aq.Pf.Isotropic.Induced.averaged",
    "Upq.Aq.Pf.Isotropic.Induced.family",
    "Upq.Aq.Pf.Isotropic.Induced.family_opposite",
    "Upq.Aq.Blocks.Valid.ordered",
    "Upq.Aq.Blocks.Restricts.inner",
    "Upq.Aq.Blocks.ordered_parameter_iff",
    "Upq.Aq.Blocks.split_slots",
    "Upq.Aq.Pf.Isotropic.Chamber.typeL",
    "Upq.UnitaryPair.Flag.reorder",
    "Upq.UnitaryPair.Flag.ties",
    "Upq.Angular.Transposition.adjacent",
    "Upq.Angular.Cone.reflection",
    "Upq.Picture.CompactModel.cone",
    "Upq.Picture.CompactModel.plane",
    "Upq.Oscillator.Tensor.integrable",
    "Upq.Oscillator.Tensor.annihilates",
    "Upq.Oscillator.Stage.tensorPairing",
    "Upq.Oscillator.Stage.Actions.reciprocity",
    "Upq.Oscillator.Stage.Actions.schur",
    "Upq.Oscillator.Stage.Actions.seeSaw",
    "Upq.Oscillator.Stage.Actions.duality",
    "Upq.Oscillator.Central.shift",
    "Upq.Oscillator.Stage.character",
    "Upq.Oscillator.Stage.Coordinates.fits",
    "Upq.Oscillator.Stage.Coordinates.cauchy",
    "Upq.Oscillator.Stage.Coordinates.lower",
    "Upq.Oscillator.Stage.Coordinates.Factors.bounded",
    "Upq.Oscillator.Stage.ColumnsExtension.Lift.added",
]
CHAMBERS = {"Upq.Aq.External.finiteCohomology", "Upq.Aq.External.principalComparison"}
CLASSIFICATION = CHAMBERS | {"Upq.Aq.External.thetaClassification"}
STAGES = CHAMBERS | {"Upq.Aq.External.standardStages", "Upq.Aq.External.weaklyGoodVanishing"}
REAL_INDUCTION = CHAMBERS | {"Upq.Aq.External.realComparison", "Upq.Aq.External.transferOfStandards"}
LOWEST = {"Upq.External.weakStandards", "Upq.External.unitaryLowest"}

EXPECTED = {
    "Upq.Aq.Vogan.Data.Standard.finite_series": CHAMBERS,
    "Upq.Aq.Vogan.Data.Standard.real_series": REAL_INDUCTION,
    "Upq.Aq.External.realInduction": REAL_INDUCTION,
    "Upq.Aq.Blocks.Factors.good_product": CHAMBERS,
    "Upq.Aq.Blocks.Factors.induce_type": {"Upq.Aq.External.weaklyGoodVanishing"},
    "Upq.Aq.Blocks.Factors.select": STAGES,
    "Upq.Aq.External.inductionOfConstituents": STAGES,
    "Upq.Aq.Vogan.Data.change": CHAMBERS,
    "Upq.Aq.External.classification": CLASSIFICATION,
    "Upq.UnitaryPair.Flag.quotient_lowest": LOWEST,
    "Upq.Aq.Blocks.determinant_module": CLASSIFICATION,
    "Upq.Aq.External.separatedPartition": STAGES,
    "Upq.Aq.External.consecutiveInduction": STAGES,
    "Upq.Aq.External.langlands": {"Upq.Aq.External.parameterUniqueness"},
    "Upq.Aq.External.methodII": REAL_INDUCTION,
    "Upq.External.standardGeneration": LOWEST,
    "Upq.WeakStandards.survives": {"Upq.External.unitaryLowest"},
    "Upq.External.ordinaryFock": {"Upq.External.polynomialOscillator"},
    "Upq.External.compactModel": {"Upq.External.weakStandards"},
    "Upq.External.minimalInduction": {"Upq.External.weakStandards"},
    "Upq.External.principal_induction": {"Upq.External.weakStandards"},
    "Upq.External.flag": {"Upq.External.weakStandards"},
    "Upq.External.flagIntertwiners": {"Upq.External.weakStandards"},
    "Upq.External.adjacentFlags": {"Upq.External.weakStandards"},
    "Upq.UnitaryPair.Flag.lowest_quotients": LOWEST,
    "Upq.Datum.block_inequalities": CLASSIFICATION,
    "Upq.Aq.External.blattnerCauchy": {"Upq.Aq.External.blattner"},
    "Upq.Aq.External.compact_euler": {"Upq.Aq.External.blattner"},
    "Upq.Aq.Pf.External.principalSeries": {"Upq.External.weakStandards"},
    "Upq.Aq.Pf.finite_tests": CLASSIFICATION,
    "Upq.Aq.Pf.spectral_length": CLASSIFICATION,
    "Upq.Aq.Pf.WeylTensor.finite_euler": CLASSIFICATION,
    "Upq.Aq.Pf.WeylTensor.euler_congr": CLASSIFICATION,
    "Upq.Aq.Pf.WeylTensor.FiniteInduction.invariant": CLASSIFICATION,
    "Upq.Aq.Pf.WeylTensor.FiniteInduction.expansion": CLASSIFICATION,
    "Upq.Aq.Pf.External.compactCharacter": CLASSIFICATION | {"Upq.Aq.Pf.External.finiteBlattner"},
    "Upq.External.oscillator": {"Upq.External.polynomialOscillator"},
    "Upq.Datum.lowest_unique": CLASSIFICATION,
    "Upq.Datum.principal_series": CLASSIFICATION | LOWEST | REAL_INDUCTION,
    "Upq.Aq.Pf.formulas": CLASSIFICATION | {"Upq.External.weakStandards", "Upq.Aq.External.trapa", "Upq.Aq.Pf.External.finiteBlattner"},
}
# These are definitions. Lean prints their assumptions separately from the theorem table.
CONSTRUCTIONS = {
    "Upq.Aq.BlockInduction.normalized": set(),
    "Upq.Cartan.ofPolarMeasure": set(),
    "Upq.Oscillator.Joint.tensor": set(),
    "Upq.Oscillator.Grid.form": set(),
    "Upq.Oscillator.Joint.Polynomial.poly": set(),
    "Upq.Oscillator.Joint.Polynomial.stage": set(),
    "Upq.Oscillator.Gaussian.moment": set(),
    "Upq.Oscillator.Stage.Coordinates.extension": set(),
    "Upq.Aq.Pf.Isotropic.Induced.picture": set(),
    "Upq.Aq.Pf.WeylTensor.exteriorOperation": set(),
    "Upq.Aq.Pf.WeylTensor.EulerOperation.induction": set(),
    "Upq.Aq.Pf.WeylTensor.FiniteInduction.operation": CLASSIFICATION,
    "Upq.Aq.Pf.External.cohomologicalEuler": CLASSIFICATION,
    "Upq.Aq.Pf.External.eulerInduction": CLASSIFICATION,
    "Upq.Aq.Pf.External.leviCharacters": CLASSIFICATION | {"Upq.Aq.External.trapa"},
}
REPLACEMENTS = [*UNCONDITIONAL, *EXPECTED, *CONSTRUCTIONS]

LINK = re.compile(r'\[([^]]+)\]\(([^#\s]+\.lean)#L(\d+) "([\w.]+)"\)')
PRINTED = re.compile(r"\[Printed type\]\([^)]*axiom-statements\.txt#L(\d+)\)")
SOURCE = re.compile(r"- .+, \[\*(.+)\*\]\(https://[^)]+\), .+\(\d{4}\).+\.")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def catalogue():
    text = CATALOGUE.read_text("utf-8-sig")
    sections = re.split(r"^### (\d+)\. ", text, flags=re.M)
    notes = CATALOGUE.with_name("Justification.md").read_text("utf-8-sig")
    justifications = {h.lower().replace(" ", "-") for h in re.findall(r"^##+ (.+)$", notes, re.M)}
    labels = ["Statement", "References", "Lean"]
    require(list(map(int, sections[1::2])) == list(range(1, 12)), "Check entry numbering")
    recorded = {}
    counts = dict(re.findall(r"^\| \[([^]]+)\]\([^)]*\)[^|]*\| (\d+) \|$", sections[0], re.M))
    for num, body in zip(sections[1::2], sections[2::2]):
        body = body.partition("\n## ")[0]
        fields = re.split(r"^\*\*([^*\n]+)\.\*\*", body, flags=re.M)
        require(fields[1::2] == labels, f"Expected {labels} in order in entry {num}")
        parts = dict(zip(labels, map(str.strip, fields[2::2])))
        for label, value in parts.items():
            require(value, f"Empty {label} in entry {num}")
        works = set()
        for item in parts["References"].splitlines():
            source = SOURCE.fullmatch(item)
            require(source and source[1] not in works, f"Check bibliography in entry {num}: {item}")
            works.add(source[1])
        row = parts["Lean"]
        require("\n" not in row, f"Expected a single line of links in entry {num}")
        links = row.split(" · ")
        target = re.fullmatch(r"\[Justification\]\(Justification\.md#([a-z0-9-]+)\)", links.pop())
        require(target and target[1] in justifications, f"Check justification for entry {num}")
        grouped = num in {"2", "3", "4", "6", "7", "10"}
        if grouped:
            require(re.findall(r"^\(([ab])\) ", parts["Statement"], re.M) == ["a", "b"],
                    f"Check parts (a) and (b) in entry {num}")
        expected = ["(a)", "(b)"] if grouped else [""]
        while links:
            link = LINK.fullmatch(links.pop(0))
            require(link, f"Check declaration links in entry {num}")
            label, file, line, name = link.groups()
            path = (CATALOGUE.parent / file).resolve()
            require(path.is_relative_to(ROOT / "Upq"), f"Check path for entry {num}")
            decl = path.read_text("utf-8-sig").splitlines()[int(line)-1].split()
            require(len(decl) > 1 and name.endswith("." + decl[1]), f"{name} at {file}:{line}")
            if decl[0] == "theorem":
                require(not expected and name in EXPECTED, f"Check linked proof {name}")
                continue
            require(decl[0] == "axiom" and expected, f"Unexpected assumption {name} in entry {num}")
            suffix = expected.pop(0)
            prefix = "Assumption " + suffix if suffix else "External assumption"
            require(label.startswith(prefix), f"Check label of {name}")
            require(name not in recorded, f"Repeated declaration {name}")
            recorded[name] = num + suffix
            require(links and PRINTED.fullmatch(links.pop(0)), f"Missing printed type for {name}")
        require(not expected, f"Missing assumption in entry {num}")
    count = sum(len(re.findall(r"^axiom ", f.read_text("utf-8-sig"), re.M))
                for f in [ROOT / "Upq.lean", *(ROOT / "Upq").rglob("*.lean")])
    require(count == len(recorded), "Unlisted project axiom")
    return recorded, counts


def check_dependencies(recorded, counts):
    with (REPORT / "theorems.tsv").open(encoding="utf-8-sig", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
        table = {r["theorem"]: set(filter(None, r["assumptions"].split(", "))) for r in rows}
    printed = (REPORT / "dependencies.txt").read_text("utf-8-sig")
    for title, name in RESULTS.items():
        match = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", printed, re.M)
        require(match, f"Missing printed dependencies for {title}")
        axioms = {a.strip() for a in match[1].split(",")} - {"propext", "Classical.choice", "Quot.sound"}
        diff = axioms ^ table[name]
        require(not diff, f"{title} uses different axioms: {sorted(diff)}")
        require(counts.get(title) == str(len(axioms)), f"Incorrect catalogue count for {title}")
        print(title, len(table[name]))
    for version in ["characters", "degree", "explicit", "image", "roots", "spectrum"]:
        require(table["Upq.theorem13_" + version] == table["Upq.theorem13"],
                f"Different dependencies in Theorem 1.3 ({version})")
    require(table["Upq.weakly_fair_characters"] == table["Upq.theorem13"],
            "Different dependencies in the weakly fair formulation")
    require(set(recorded) == table["Upq.corollary14"] ==
            (table["Upq.theorem11"] | table["Upq.theorem13"]), "Check union of assumptions")
    shared = table["Upq.theorem11"] & table["Upq.theorem13"]
    require(len(shared) == 8 and {recorded[a] for a in shared} ==
            {"1", "2(a)", "2(b)", "3(a)", "3(b)", "4(a)", "5", "6(a)"}, "Check shared assumptions")
    require({recorded[a] for a in table["Upq.theorem11"] - shared} == {"11"},
            "Check the theta correspondence in Theorem 1.1")
    for name in UNCONDITIONAL:
        require(name in table and not table[name], f"Expected {name} without project axioms")
    for name, allowed in EXPECTED.items():
        require(table.get(name) == allowed, f"Check dependencies of {name}: {table.get(name)}")
    require(all(set(deps) <= set(recorded) for deps in table.values()), "Unknown project axiom")
    for name in [*UNCONDITIONAL, *EXPECTED]:
        require(name in table, f"Missing derived theorem {name}")
        if not table[name]:
            print(name, "uses no project axioms")
            continue
        print(name, "uses entries", ", ".join(
            recorded[a] for a in recorded if a in table[name]))


def write_statements(recorded):
    commands = ["import Upq", "set_option pp.proofs false"]
    commands += ["#print " + name for name in recorded]
    commands += ["#print axioms " + name for name in REPLACEMENTS]
    run = subprocess.run(["lean", "-j2", "--trust=0", "--stdin"], cwd=ROOT,
                         input="\n".join(commands) + "\n", encoding="utf-8", capture_output=True)
    require(not run.returncode, run.stdout + run.stderr)
    require("sorryAx" not in run.stdout, "Unexpected unproved dependency")
    for name in recorded:
        require(f"axiom {name}" in run.stdout, f"No axiom printed for {name}")
    text = "\n".join(line.rstrip() for line in run.stdout.splitlines()) + "\n"
    (REPORT / "axiom-statements.txt").write_text(text, encoding="utf-8", newline="\n")


def check_printed_types(recorded):
    lines = (REPORT / "axiom-statements.txt").read_text("utf-8-sig").splitlines()
    statements = "\n".join(lines)
    with (REPORT / "theorems.tsv").open(encoding="utf-8-sig", newline="") as f:
        table = {r["theorem"]: set(filter(None, r["assumptions"].split(", ")))
                 for r in csv.DictReader(f, delimiter="\t") if r["theorem"] in REPLACEMENTS}
    table.update(CONSTRUCTIONS)
    for name in REPLACEMENTS:
        m = re.search(rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", statements, re.M)
        require(m, f"Missing axiom report for {name}")
        used = {a.strip() for a in m[1].split(",")} - {"propext", "Classical.choice", "Quot.sound"}
        require(used == table[name], f"Check printed assumptions for {name}")
    text = CATALOGUE.read_text("utf-8-sig")
    anchors = PRINTED.findall(text)
    require(len(anchors) == len(recorded), "Missing links to the printed types")
    for name, line in zip(recorded, anchors):
        require(lines[int(line)-1].startswith("axiom " + name + " :"),
                f"Check the link to the printed statement of {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--statements", action="store_true")
    args = parser.parse_args()
    recorded, counts = catalogue()
    check_dependencies(recorded, counts)
    if args.statements:
        write_statements(recorded)
    check_printed_types(recorded)
