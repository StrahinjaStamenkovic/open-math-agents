"""Generate the chunked Lean disproofs of A171481 / A171482 Conjecture 2 (lim a(n)/n).

The sequence values are inserted as a literal binary trie by an elaborator (computed at elaboration time); the kernel
then *verifies* the recurrence and the window bound in independent chunks of W indices (one declaration each, so the
kernel's caches are freed between chunks), and an induction identifies the trie with the real sequence.
"""
import sys

W = 1024

CFG = {
    "a171481": dict(S0=0, B=45455, T=167725, U=2718, D=18, ns="A171481Lim", stmt="OMA.S_oeis_a171481_lim",
                    title="A171481", seeds="a(0) = 0, a(1) = a(2) = 1", target="Real.exp 1 / 10",
                    conj="lim_{n -> infinity} a(n)/n = e/10", extra="while e/10 > 0.2718"),
    "a171482": dict(S0=1, B=4982, T=14981, U=3333, D=14, ns="A171482Lim", stmt="OMA.S_oeis_a171482_lim",
                    title="A171482", seeds="a(0) = a(1) = a(2) = 1", target="1 / 3",
                    conj="lim_{n -> infinity} a(n)/n = 1/3", extra="while 1/3 > 0.3333"),
}


def gen(key):
    c = CFG[key]
    S0, B, T, U, D = c["S0"], c["B"], c["T"], c["U"], c["D"]
    NC = (T + 1 + W - 1) // W
    assert NC * W <= 2 ** D
    # sanity: recompute and check the certificate in Python
    a = [S0, 1, 1]
    for n in range(3, NC * W):
        p = a[n - 1]
        a.append(a[p] + a[n - p - 2])
    assert all(10000 * a[n] <= U * (n + 2) for n in range(B, NC * W))
    assert B <= a[T] and B + a[T] + 1 <= T
    U2 = 2 * U
    if key == "a171481":
        final = """  have := le_of_tendsto_of_tendsto h hg hle
  have he := Real.exp_one_gt_d9
  linarith"""
    else:
        final = """  have := le_of_tendsto_of_tendsto h hg hle
  norm_num at this"""
    chunks = "\n".join(f"theorem ck_{i} : chk {i} = true := by decide +kernel" for i in range(NC))
    chain = "\n".join(f"  have h{i + 1} := allUpTo_succ {i} h{i} ck_{i}" for i in range(NC))
    return f"""import Mathlib

/-!
# OEIS {c['title']}, Conjecture 2 is false

Source: https://oeis.org/{c['title']}: a(n) = a(a(n-1)) + a(n - a(n-1) - 2) with {c['seeds']}.
"Conjecture 2: {c['conj']}."

The statement quantifies over every function satisfying the defining recurrence (as the merged statement of
Conjecture 1 does). It is refuted: the sequence exists, and 10000 a(n) ≤ {U} (n+2) for every n ≥ {B},
{c['extra']}.

Method: the values a(0..{NC * W - 1}) are written into a literal binary trie by an elaborator (`tab_lit%`). Nothing
about them is trusted: the kernel re-checks the recurrence and the bound at every index, in {NC} chunks of {W}
(`ck_i`), and `g_eq` proves by induction that the trie agrees with the sequence. A trap lemma then propagates the
bound to every n ≥ {B}.
-/

namespace {c['stmt']}

open Filter Topology

theorem main : ∀ a : ℕ → ℕ, a 0 = {S0} → a 1 = 1 → a 2 = 1 →
    (∀ n : ℕ, 3 ≤ n → a n = a (a (n - 1)) + a (n - a (n - 1) - 2)) →
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 ({c['target']})) := by
  sorry

end {c['stmt']}

namespace {c['ns']}

open Filter Topology

/-! ### The sequence (index clamped, so the definition is obviously total) -/

def q : ℕ → ℕ
  | 0 => {S0}
  | 1 => 1
  | 2 => 1
  | n + 3 => q (min (q (n + 2)) (n + 2)) + q (n + 3 - q (n + 2) - 2)
termination_by n => n
decreasing_by all_goals omega

theorem q_step (n : ℕ) (hn : 3 ≤ n) (h : q (n - 1) ≤ n - 1) :
    q n = q (q (n - 1)) + q (n - q (n - 1) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega] at h ⊢
  rw [q, min_eq_left h]

/-- Invariant (as in the accepted proof of Conjecture 1): steps are 0 or 1 and q n + 2 ≤ max n 4. -/
theorem q_inv (n : ℕ) : (q n = q (n - 1) ∨ q n = q (n - 1) + 1) ∧ q n + 2 ≤ max n 4 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> simp [q]
    have hb1 : q (n - 1) ≤ n - 1 := by have := (ih (n - 1) (by omega)).2; omega
    have hb2 : q (n - 1 - 1) ≤ n - 1 - 1 := by have := (ih (n - 1 - 1) (by omega)).2; omega
    have r1 := q_step n (by omega) hb1
    have e := q_step (n - 1) (by omega) hb2
    obtain ⟨h | h, b⟩ := ih (n - 1) (by omega)
    · have := (ih (n - q (n - 1) - 2) (by omega)).1
      rw [show n - 1 - q (n - 1 - 1) - 2 = n - q (n - 1) - 2 - 1 by omega, ← h] at e
      omega
    · have := (ih (q (n - 1 - 1) + 1) (by omega)).1
      rw [show n - 1 - q (n - 1 - 1) - 2 = n - q (n - 1) - 2 by omega] at e
      rw [Nat.add_sub_cancel, ← h] at this
      omega

theorem q_rec (n : ℕ) (hn : 3 ≤ n) : q n = q (q (n - 1)) + q (n - q (n - 1) - 2) :=
  q_step n hn (by have := (q_inv (n - 1)).2; omega)

theorem q_mono {{m n : ℕ}} (h : m ≤ n) : q m ≤ q n := by
  induction n with
  | zero => simp at h; subst h; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · have := ih (by omega); rcases (q_inv (n + 1)).1 with e | e <;> simp at e <;> omega
    · rw [show m = n + 1 by omega]

theorem q_gap_mono {{m n : ℕ}} (h : m ≤ n) (hm : 4 ≤ m) : m - q m ≤ n - q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have := ih (by omega)
      have b := (q_inv n).2
      rcases (q_inv (n + 1)).1 with e | e <;> simp at e <;> omega
    · rw [show m = n + 1 by omega]

/-! ### A literal table of values (untrusted; verified below) -/

inductive Tr where
  | lf (v : ℕ)
  | nd (l r : Tr)

/-- Lookup in a trie of depth `d`, indexed by the binary digits of `k`, least significant first. -/
def tget : ℕ → Tr → ℕ → ℕ
  | 0, .lf v, _ => v
  | d + 1, .nd l r, k => if k % 2 = 0 then tget d l (k / 2) else tget d r (k / 2)
  | _, _, _ => 0

def D : ℕ := {D}
def W : ℕ := {W}
def NC : ℕ := {NC}
def B : ℕ := {B}
def T : ℕ := {T}
def U : ℕ := {U}

/-- Values computed at elaboration time (only used to *produce* the literal below). -/
def seqArr (N : ℕ) : Array ℕ := Id.run do
  let mut a : Array ℕ := #[{S0}, 1, 1]
  for n in [3:N] do
    let p := a[n - 1]!
    a := a.push (a[p]! + a[n - p - 2]!)
  return a

open Lean in
def trExpr (f : ℕ → ℕ) : ℕ → Expr
  | 0 => mkApp (mkConst ``Tr.lf) (mkRawNatLit (f 0))
  | d + 1 => mkApp2 (mkConst ``Tr.nd) (trExpr (fun k => f (2 * k)) d) (trExpr (fun k => f (2 * k + 1)) d)

open Lean Elab Term in
elab "tab_lit%" : term => do
  let a := seqArr ({NC} * {W})
  return trExpr (fun k => a.getD k 0) {D}

noncomputable def TAB : Tr := tab_lit%

noncomputable def g (k : ℕ) : ℕ := tget D TAB k

noncomputable def okRec (n : ℕ) : Bool :=
  if n = 0 then g n == {S0} else if n < 3 then g n == 1 else g n == g (g (n - 1)) + g (n - g (n - 1) - 2)

noncomputable def okBnd (n : ℕ) : Bool := n < B || 10000 * g n ≤ U * (n + 2)

noncomputable def ok (n : ℕ) : Bool := okRec n && okBnd n

noncomputable def chk (c : ℕ) : Bool := (List.range' (c * W) W).all ok

/-! ### Kernel checks, one chunk of {W} indices per declaration -/

set_option maxHeartbeats 0
-- without this, each chunk's elaboration snapshot keeps its memory alive (~64 MB per chunk)
set_option Elab.async false

{chunks}

theorem par : B ≤ g T ∧ B + g T + 1 ≤ T := by decide +kernel

/-! ### From the checks to the sequence -/

def allUpTo (m : ℕ) : Prop := ∀ c < m, chk c = true

theorem allUpTo_succ (m : ℕ) (h : allUpTo m) (hm : chk m = true) : allUpTo (m + 1) := by
  intro c hc
  rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h' | rfl
  · exact h c h'
  · exact hm

theorem ck_all : allUpTo NC := by
  have h0 : allUpTo 0 := fun c hc => absurd hc (Nat.not_lt_zero _)
{chain}
  exact h{NC}

theorem ok_all (n : ℕ) (hn : n < NC * W) : ok n = true := by
  have hc := ck_all (n / W) (by unfold NC W at *; omega)
  unfold chk at hc
  exact List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨by unfold W; omega, by unfold W; omega⟩)

theorem rec_of_ok {{n : ℕ}} (h : ok n = true) :
    (n = 0 → g n = {S0}) ∧ (n ≠ 0 → n < 3 → g n = 1) ∧
      (3 ≤ n → g n = g (g (n - 1)) + g (n - g (n - 1) - 2)) := by
  simp only [ok, okRec, Bool.and_eq_true] at h
  obtain ⟨h1, _⟩ := h
  refine ⟨fun h0 => ?_, fun h0 h3 => ?_, fun h3 => ?_⟩
  · simpa [h0] using h1
  · simpa [h0, h3] using h1
  · simpa [show n ≠ 0 by omega, show ¬ n < 3 by omega] using h1

theorem bnd_of_ok {{n : ℕ}} (h : ok n = true) (hn : B ≤ n) : 10000 * g n ≤ U * (n + 2) := by
  simp only [ok, okBnd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

theorem g_eq (n : ℕ) (hn : n < NC * W) : g n = q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨r0, r1, r3⟩ := rec_of_ok (ok_all n hn)
    by_cases h0 : n = 0
    · subst h0; rw [r0 rfl]; simp [q]
    by_cases h3 : n < 3
    · rw [r1 h0 h3]; rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> simp [q]
    · have hb := (q_inv (n - 1)).2
      have e1 := ih (n - 1) (by omega) (by omega)
      rw [r3 (by omega), e1, ih (q (n - 1)) (by omega) (by omega),
        ih (n - q (n - 1) - 2) (by omega) (by omega), q_rec n (by omega)]

/-! ### The trap: the bound propagates to every later index -/

theorem trap (n : ℕ) (hn : B ≤ n) : 10000 * q n ≤ U * (n + 2) := by
  obtain ⟨hpi, hpj⟩ := par
  rw [g_eq T (by norm_num [T, NC, W])] at hpi hpj
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hT : n ≤ T
    · rw [← g_eq n (by unfold T NC W at *; omega)]
      exact bnd_of_ok (ok_all n (by unfold T NC W at *; omega)) hn
    · have hb := (q_inv (n - 1)).2
      have hr := q_rec n (by unfold T at hT; omega)
      have hi : B ≤ q (n - 1) := le_trans hpi (q_mono (by omega))
      have hg := q_gap_mono (show T ≤ n - 1 by omega) (by unfold T; omega)
      have hj : B ≤ n - q (n - 1) - 2 := by omega
      have h1 := ih (q (n - 1)) (by unfold T at hT; omega) hi
      have h2 := ih (n - q (n - 1) - 2) (by omega) hj
      unfold U at *
      omega

/-! ### Conjecture 2 fails -/

theorem not_tendsto : ¬ Tendsto (fun n : ℕ => (q n : ℝ) / n) atTop (𝓝 ({c['target']})) := by
  intro h
  have hg : Tendsto (fun n : ℕ => ({U} : ℝ) / 10000 + ({U2} : ℝ) / 10000 * (1 / (n : ℝ))) atTop
      (𝓝 (({U} : ℝ) / 10000)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (({U2} : ℝ) / 10000)
    simpa using this.const_add (({U} : ℝ) / 10000)
  have hle : ∀ᶠ n : ℕ in atTop, (q n : ℝ) / n ≤
      ({U} : ℝ) / 10000 + ({U2} : ℝ) / 10000 * (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop B, eventually_gt_atTop 0] with n hB hn0
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have ht := trap n hB
    unfold U at ht
    have ht' : (10000 : ℝ) * q n ≤ {U} * ((n : ℝ) + 2) := by exact_mod_cast ht
    rw [div_le_iff₀ hn]
    field_simp
    nlinarith
{final}

theorem solution : ¬ (type_of% @{c['stmt']}.main) := by
  intro h
  exact not_tendsto (h q (by simp [q]) (by simp [q]) (by simp [q]) q_rec)

#print axioms solution

end {c['ns']}
"""


if __name__ == "__main__":
    for key in sys.argv[1:]:
        name = {"a171481": "A171481_limit.lean", "a171482": "A171482_limit.lean"}[key]
        open(name, "w", encoding="utf8").write(gen(key))
        print("wrote", name)
