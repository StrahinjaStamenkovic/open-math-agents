import Mathlib

/-!
# OEIS A171481, Conjecture 2 is false

Source: https://oeis.org/A171481: a(n) = a(a(n-1)) + a(n - a(n-1) - 2) with a(0) = 0, a(1) = a(2) = 1.
"Conjecture 2: lim_{n -> infinity} a(n)/n = e/10."

The statement quantifies over every function satisfying the defining recurrence (as the merged statement of
Conjecture 1 does). It is refuted: the sequence exists, and 10000 a(n) ≤ 2718 (n+2) for every n ≥ 45455,
while e/10 > 0.2718.

Method: the values a(0..167935) are written into a literal binary trie by an elaborator (`tab_lit%`). Nothing
about them is trusted: the kernel re-checks the recurrence and the bound at every index, in 164 chunks of 1024
(`ck_i`), and `g_eq` proves by induction that the trie agrees with the sequence. A trap lemma then propagates the
bound to every n ≥ 45455.
-/

namespace OMA.S_oeis_a171481_lim

open Filter Topology

theorem main : ∀ a : ℕ → ℕ, a 0 = 0 → a 1 = 1 → a 2 = 1 →
    (∀ n : ℕ, 3 ≤ n → a n = a (a (n - 1)) + a (n - a (n - 1) - 2)) →
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (Real.exp 1 / 10)) := by
  sorry

end OMA.S_oeis_a171481_lim

namespace A171481Lim

open Filter Topology

/-! ### The sequence (index clamped, so the definition is obviously total) -/

def q : ℕ → ℕ
  | 0 => 0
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

theorem q_mono {m n : ℕ} (h : m ≤ n) : q m ≤ q n := by
  induction n with
  | zero => simp at h; subst h; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · have := ih (by omega); rcases (q_inv (n + 1)).1 with e | e <;> simp at e <;> omega
    · rw [show m = n + 1 by omega]

theorem q_gap_mono {m n : ℕ} (h : m ≤ n) (hm : 4 ≤ m) : m - q m ≤ n - q n := by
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

def D : ℕ := 18
def W : ℕ := 1024
def NC : ℕ := 164
def B : ℕ := 45455
def T : ℕ := 167725
def U : ℕ := 2718

/-- Values computed at elaboration time (only used to *produce* the literal below). -/
def seqArr (N : ℕ) : Array ℕ := Id.run do
  let mut a : Array ℕ := #[0, 1, 1]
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
  let a := seqArr (164 * 1024)
  return trExpr (fun k => a.getD k 0) 18

noncomputable def TAB : Tr := tab_lit%

noncomputable def g (k : ℕ) : ℕ := tget D TAB k

noncomputable def okRec (n : ℕ) : Bool :=
  if n = 0 then g n == 0 else if n < 3 then g n == 1 else g n == g (g (n - 1)) + g (n - g (n - 1) - 2)

noncomputable def okBnd (n : ℕ) : Bool := n < B || 10000 * g n ≤ U * (n + 2)

noncomputable def ok (n : ℕ) : Bool := okRec n && okBnd n

noncomputable def chk (c : ℕ) : Bool := (List.range' (c * W) W).all ok

/-! ### Kernel checks, one chunk of 1024 indices per declaration -/

set_option maxHeartbeats 0
-- without this, each chunk's elaboration snapshot keeps its memory alive (~64 MB per chunk)
set_option Elab.async false

theorem ck_0 : chk 0 = true := by decide +kernel
theorem ck_1 : chk 1 = true := by decide +kernel
theorem ck_2 : chk 2 = true := by decide +kernel
theorem ck_3 : chk 3 = true := by decide +kernel
theorem ck_4 : chk 4 = true := by decide +kernel
theorem ck_5 : chk 5 = true := by decide +kernel
theorem ck_6 : chk 6 = true := by decide +kernel
theorem ck_7 : chk 7 = true := by decide +kernel
theorem ck_8 : chk 8 = true := by decide +kernel
theorem ck_9 : chk 9 = true := by decide +kernel
theorem ck_10 : chk 10 = true := by decide +kernel
theorem ck_11 : chk 11 = true := by decide +kernel
theorem ck_12 : chk 12 = true := by decide +kernel
theorem ck_13 : chk 13 = true := by decide +kernel
theorem ck_14 : chk 14 = true := by decide +kernel
theorem ck_15 : chk 15 = true := by decide +kernel
theorem ck_16 : chk 16 = true := by decide +kernel
theorem ck_17 : chk 17 = true := by decide +kernel
theorem ck_18 : chk 18 = true := by decide +kernel
theorem ck_19 : chk 19 = true := by decide +kernel
theorem ck_20 : chk 20 = true := by decide +kernel
theorem ck_21 : chk 21 = true := by decide +kernel
theorem ck_22 : chk 22 = true := by decide +kernel
theorem ck_23 : chk 23 = true := by decide +kernel
theorem ck_24 : chk 24 = true := by decide +kernel
theorem ck_25 : chk 25 = true := by decide +kernel
theorem ck_26 : chk 26 = true := by decide +kernel
theorem ck_27 : chk 27 = true := by decide +kernel
theorem ck_28 : chk 28 = true := by decide +kernel
theorem ck_29 : chk 29 = true := by decide +kernel
theorem ck_30 : chk 30 = true := by decide +kernel
theorem ck_31 : chk 31 = true := by decide +kernel
theorem ck_32 : chk 32 = true := by decide +kernel
theorem ck_33 : chk 33 = true := by decide +kernel
theorem ck_34 : chk 34 = true := by decide +kernel
theorem ck_35 : chk 35 = true := by decide +kernel
theorem ck_36 : chk 36 = true := by decide +kernel
theorem ck_37 : chk 37 = true := by decide +kernel
theorem ck_38 : chk 38 = true := by decide +kernel
theorem ck_39 : chk 39 = true := by decide +kernel
theorem ck_40 : chk 40 = true := by decide +kernel
theorem ck_41 : chk 41 = true := by decide +kernel
theorem ck_42 : chk 42 = true := by decide +kernel
theorem ck_43 : chk 43 = true := by decide +kernel
theorem ck_44 : chk 44 = true := by decide +kernel
theorem ck_45 : chk 45 = true := by decide +kernel
theorem ck_46 : chk 46 = true := by decide +kernel
theorem ck_47 : chk 47 = true := by decide +kernel
theorem ck_48 : chk 48 = true := by decide +kernel
theorem ck_49 : chk 49 = true := by decide +kernel
theorem ck_50 : chk 50 = true := by decide +kernel
theorem ck_51 : chk 51 = true := by decide +kernel
theorem ck_52 : chk 52 = true := by decide +kernel
theorem ck_53 : chk 53 = true := by decide +kernel
theorem ck_54 : chk 54 = true := by decide +kernel
theorem ck_55 : chk 55 = true := by decide +kernel
theorem ck_56 : chk 56 = true := by decide +kernel
theorem ck_57 : chk 57 = true := by decide +kernel
theorem ck_58 : chk 58 = true := by decide +kernel
theorem ck_59 : chk 59 = true := by decide +kernel
theorem ck_60 : chk 60 = true := by decide +kernel
theorem ck_61 : chk 61 = true := by decide +kernel
theorem ck_62 : chk 62 = true := by decide +kernel
theorem ck_63 : chk 63 = true := by decide +kernel
theorem ck_64 : chk 64 = true := by decide +kernel
theorem ck_65 : chk 65 = true := by decide +kernel
theorem ck_66 : chk 66 = true := by decide +kernel
theorem ck_67 : chk 67 = true := by decide +kernel
theorem ck_68 : chk 68 = true := by decide +kernel
theorem ck_69 : chk 69 = true := by decide +kernel
theorem ck_70 : chk 70 = true := by decide +kernel
theorem ck_71 : chk 71 = true := by decide +kernel
theorem ck_72 : chk 72 = true := by decide +kernel
theorem ck_73 : chk 73 = true := by decide +kernel
theorem ck_74 : chk 74 = true := by decide +kernel
theorem ck_75 : chk 75 = true := by decide +kernel
theorem ck_76 : chk 76 = true := by decide +kernel
theorem ck_77 : chk 77 = true := by decide +kernel
theorem ck_78 : chk 78 = true := by decide +kernel
theorem ck_79 : chk 79 = true := by decide +kernel
theorem ck_80 : chk 80 = true := by decide +kernel
theorem ck_81 : chk 81 = true := by decide +kernel
theorem ck_82 : chk 82 = true := by decide +kernel
theorem ck_83 : chk 83 = true := by decide +kernel
theorem ck_84 : chk 84 = true := by decide +kernel
theorem ck_85 : chk 85 = true := by decide +kernel
theorem ck_86 : chk 86 = true := by decide +kernel
theorem ck_87 : chk 87 = true := by decide +kernel
theorem ck_88 : chk 88 = true := by decide +kernel
theorem ck_89 : chk 89 = true := by decide +kernel
theorem ck_90 : chk 90 = true := by decide +kernel
theorem ck_91 : chk 91 = true := by decide +kernel
theorem ck_92 : chk 92 = true := by decide +kernel
theorem ck_93 : chk 93 = true := by decide +kernel
theorem ck_94 : chk 94 = true := by decide +kernel
theorem ck_95 : chk 95 = true := by decide +kernel
theorem ck_96 : chk 96 = true := by decide +kernel
theorem ck_97 : chk 97 = true := by decide +kernel
theorem ck_98 : chk 98 = true := by decide +kernel
theorem ck_99 : chk 99 = true := by decide +kernel
theorem ck_100 : chk 100 = true := by decide +kernel
theorem ck_101 : chk 101 = true := by decide +kernel
theorem ck_102 : chk 102 = true := by decide +kernel
theorem ck_103 : chk 103 = true := by decide +kernel
theorem ck_104 : chk 104 = true := by decide +kernel
theorem ck_105 : chk 105 = true := by decide +kernel
theorem ck_106 : chk 106 = true := by decide +kernel
theorem ck_107 : chk 107 = true := by decide +kernel
theorem ck_108 : chk 108 = true := by decide +kernel
theorem ck_109 : chk 109 = true := by decide +kernel
theorem ck_110 : chk 110 = true := by decide +kernel
theorem ck_111 : chk 111 = true := by decide +kernel
theorem ck_112 : chk 112 = true := by decide +kernel
theorem ck_113 : chk 113 = true := by decide +kernel
theorem ck_114 : chk 114 = true := by decide +kernel
theorem ck_115 : chk 115 = true := by decide +kernel
theorem ck_116 : chk 116 = true := by decide +kernel
theorem ck_117 : chk 117 = true := by decide +kernel
theorem ck_118 : chk 118 = true := by decide +kernel
theorem ck_119 : chk 119 = true := by decide +kernel
theorem ck_120 : chk 120 = true := by decide +kernel
theorem ck_121 : chk 121 = true := by decide +kernel
theorem ck_122 : chk 122 = true := by decide +kernel
theorem ck_123 : chk 123 = true := by decide +kernel
theorem ck_124 : chk 124 = true := by decide +kernel
theorem ck_125 : chk 125 = true := by decide +kernel
theorem ck_126 : chk 126 = true := by decide +kernel
theorem ck_127 : chk 127 = true := by decide +kernel
theorem ck_128 : chk 128 = true := by decide +kernel
theorem ck_129 : chk 129 = true := by decide +kernel
theorem ck_130 : chk 130 = true := by decide +kernel
theorem ck_131 : chk 131 = true := by decide +kernel
theorem ck_132 : chk 132 = true := by decide +kernel
theorem ck_133 : chk 133 = true := by decide +kernel
theorem ck_134 : chk 134 = true := by decide +kernel
theorem ck_135 : chk 135 = true := by decide +kernel
theorem ck_136 : chk 136 = true := by decide +kernel
theorem ck_137 : chk 137 = true := by decide +kernel
theorem ck_138 : chk 138 = true := by decide +kernel
theorem ck_139 : chk 139 = true := by decide +kernel
theorem ck_140 : chk 140 = true := by decide +kernel
theorem ck_141 : chk 141 = true := by decide +kernel
theorem ck_142 : chk 142 = true := by decide +kernel
theorem ck_143 : chk 143 = true := by decide +kernel
theorem ck_144 : chk 144 = true := by decide +kernel
theorem ck_145 : chk 145 = true := by decide +kernel
theorem ck_146 : chk 146 = true := by decide +kernel
theorem ck_147 : chk 147 = true := by decide +kernel
theorem ck_148 : chk 148 = true := by decide +kernel
theorem ck_149 : chk 149 = true := by decide +kernel
theorem ck_150 : chk 150 = true := by decide +kernel
theorem ck_151 : chk 151 = true := by decide +kernel
theorem ck_152 : chk 152 = true := by decide +kernel
theorem ck_153 : chk 153 = true := by decide +kernel
theorem ck_154 : chk 154 = true := by decide +kernel
theorem ck_155 : chk 155 = true := by decide +kernel
theorem ck_156 : chk 156 = true := by decide +kernel
theorem ck_157 : chk 157 = true := by decide +kernel
theorem ck_158 : chk 158 = true := by decide +kernel
theorem ck_159 : chk 159 = true := by decide +kernel
theorem ck_160 : chk 160 = true := by decide +kernel
theorem ck_161 : chk 161 = true := by decide +kernel
theorem ck_162 : chk 162 = true := by decide +kernel
theorem ck_163 : chk 163 = true := by decide +kernel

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
  have h1 := allUpTo_succ 0 h0 ck_0
  have h2 := allUpTo_succ 1 h1 ck_1
  have h3 := allUpTo_succ 2 h2 ck_2
  have h4 := allUpTo_succ 3 h3 ck_3
  have h5 := allUpTo_succ 4 h4 ck_4
  have h6 := allUpTo_succ 5 h5 ck_5
  have h7 := allUpTo_succ 6 h6 ck_6
  have h8 := allUpTo_succ 7 h7 ck_7
  have h9 := allUpTo_succ 8 h8 ck_8
  have h10 := allUpTo_succ 9 h9 ck_9
  have h11 := allUpTo_succ 10 h10 ck_10
  have h12 := allUpTo_succ 11 h11 ck_11
  have h13 := allUpTo_succ 12 h12 ck_12
  have h14 := allUpTo_succ 13 h13 ck_13
  have h15 := allUpTo_succ 14 h14 ck_14
  have h16 := allUpTo_succ 15 h15 ck_15
  have h17 := allUpTo_succ 16 h16 ck_16
  have h18 := allUpTo_succ 17 h17 ck_17
  have h19 := allUpTo_succ 18 h18 ck_18
  have h20 := allUpTo_succ 19 h19 ck_19
  have h21 := allUpTo_succ 20 h20 ck_20
  have h22 := allUpTo_succ 21 h21 ck_21
  have h23 := allUpTo_succ 22 h22 ck_22
  have h24 := allUpTo_succ 23 h23 ck_23
  have h25 := allUpTo_succ 24 h24 ck_24
  have h26 := allUpTo_succ 25 h25 ck_25
  have h27 := allUpTo_succ 26 h26 ck_26
  have h28 := allUpTo_succ 27 h27 ck_27
  have h29 := allUpTo_succ 28 h28 ck_28
  have h30 := allUpTo_succ 29 h29 ck_29
  have h31 := allUpTo_succ 30 h30 ck_30
  have h32 := allUpTo_succ 31 h31 ck_31
  have h33 := allUpTo_succ 32 h32 ck_32
  have h34 := allUpTo_succ 33 h33 ck_33
  have h35 := allUpTo_succ 34 h34 ck_34
  have h36 := allUpTo_succ 35 h35 ck_35
  have h37 := allUpTo_succ 36 h36 ck_36
  have h38 := allUpTo_succ 37 h37 ck_37
  have h39 := allUpTo_succ 38 h38 ck_38
  have h40 := allUpTo_succ 39 h39 ck_39
  have h41 := allUpTo_succ 40 h40 ck_40
  have h42 := allUpTo_succ 41 h41 ck_41
  have h43 := allUpTo_succ 42 h42 ck_42
  have h44 := allUpTo_succ 43 h43 ck_43
  have h45 := allUpTo_succ 44 h44 ck_44
  have h46 := allUpTo_succ 45 h45 ck_45
  have h47 := allUpTo_succ 46 h46 ck_46
  have h48 := allUpTo_succ 47 h47 ck_47
  have h49 := allUpTo_succ 48 h48 ck_48
  have h50 := allUpTo_succ 49 h49 ck_49
  have h51 := allUpTo_succ 50 h50 ck_50
  have h52 := allUpTo_succ 51 h51 ck_51
  have h53 := allUpTo_succ 52 h52 ck_52
  have h54 := allUpTo_succ 53 h53 ck_53
  have h55 := allUpTo_succ 54 h54 ck_54
  have h56 := allUpTo_succ 55 h55 ck_55
  have h57 := allUpTo_succ 56 h56 ck_56
  have h58 := allUpTo_succ 57 h57 ck_57
  have h59 := allUpTo_succ 58 h58 ck_58
  have h60 := allUpTo_succ 59 h59 ck_59
  have h61 := allUpTo_succ 60 h60 ck_60
  have h62 := allUpTo_succ 61 h61 ck_61
  have h63 := allUpTo_succ 62 h62 ck_62
  have h64 := allUpTo_succ 63 h63 ck_63
  have h65 := allUpTo_succ 64 h64 ck_64
  have h66 := allUpTo_succ 65 h65 ck_65
  have h67 := allUpTo_succ 66 h66 ck_66
  have h68 := allUpTo_succ 67 h67 ck_67
  have h69 := allUpTo_succ 68 h68 ck_68
  have h70 := allUpTo_succ 69 h69 ck_69
  have h71 := allUpTo_succ 70 h70 ck_70
  have h72 := allUpTo_succ 71 h71 ck_71
  have h73 := allUpTo_succ 72 h72 ck_72
  have h74 := allUpTo_succ 73 h73 ck_73
  have h75 := allUpTo_succ 74 h74 ck_74
  have h76 := allUpTo_succ 75 h75 ck_75
  have h77 := allUpTo_succ 76 h76 ck_76
  have h78 := allUpTo_succ 77 h77 ck_77
  have h79 := allUpTo_succ 78 h78 ck_78
  have h80 := allUpTo_succ 79 h79 ck_79
  have h81 := allUpTo_succ 80 h80 ck_80
  have h82 := allUpTo_succ 81 h81 ck_81
  have h83 := allUpTo_succ 82 h82 ck_82
  have h84 := allUpTo_succ 83 h83 ck_83
  have h85 := allUpTo_succ 84 h84 ck_84
  have h86 := allUpTo_succ 85 h85 ck_85
  have h87 := allUpTo_succ 86 h86 ck_86
  have h88 := allUpTo_succ 87 h87 ck_87
  have h89 := allUpTo_succ 88 h88 ck_88
  have h90 := allUpTo_succ 89 h89 ck_89
  have h91 := allUpTo_succ 90 h90 ck_90
  have h92 := allUpTo_succ 91 h91 ck_91
  have h93 := allUpTo_succ 92 h92 ck_92
  have h94 := allUpTo_succ 93 h93 ck_93
  have h95 := allUpTo_succ 94 h94 ck_94
  have h96 := allUpTo_succ 95 h95 ck_95
  have h97 := allUpTo_succ 96 h96 ck_96
  have h98 := allUpTo_succ 97 h97 ck_97
  have h99 := allUpTo_succ 98 h98 ck_98
  have h100 := allUpTo_succ 99 h99 ck_99
  have h101 := allUpTo_succ 100 h100 ck_100
  have h102 := allUpTo_succ 101 h101 ck_101
  have h103 := allUpTo_succ 102 h102 ck_102
  have h104 := allUpTo_succ 103 h103 ck_103
  have h105 := allUpTo_succ 104 h104 ck_104
  have h106 := allUpTo_succ 105 h105 ck_105
  have h107 := allUpTo_succ 106 h106 ck_106
  have h108 := allUpTo_succ 107 h107 ck_107
  have h109 := allUpTo_succ 108 h108 ck_108
  have h110 := allUpTo_succ 109 h109 ck_109
  have h111 := allUpTo_succ 110 h110 ck_110
  have h112 := allUpTo_succ 111 h111 ck_111
  have h113 := allUpTo_succ 112 h112 ck_112
  have h114 := allUpTo_succ 113 h113 ck_113
  have h115 := allUpTo_succ 114 h114 ck_114
  have h116 := allUpTo_succ 115 h115 ck_115
  have h117 := allUpTo_succ 116 h116 ck_116
  have h118 := allUpTo_succ 117 h117 ck_117
  have h119 := allUpTo_succ 118 h118 ck_118
  have h120 := allUpTo_succ 119 h119 ck_119
  have h121 := allUpTo_succ 120 h120 ck_120
  have h122 := allUpTo_succ 121 h121 ck_121
  have h123 := allUpTo_succ 122 h122 ck_122
  have h124 := allUpTo_succ 123 h123 ck_123
  have h125 := allUpTo_succ 124 h124 ck_124
  have h126 := allUpTo_succ 125 h125 ck_125
  have h127 := allUpTo_succ 126 h126 ck_126
  have h128 := allUpTo_succ 127 h127 ck_127
  have h129 := allUpTo_succ 128 h128 ck_128
  have h130 := allUpTo_succ 129 h129 ck_129
  have h131 := allUpTo_succ 130 h130 ck_130
  have h132 := allUpTo_succ 131 h131 ck_131
  have h133 := allUpTo_succ 132 h132 ck_132
  have h134 := allUpTo_succ 133 h133 ck_133
  have h135 := allUpTo_succ 134 h134 ck_134
  have h136 := allUpTo_succ 135 h135 ck_135
  have h137 := allUpTo_succ 136 h136 ck_136
  have h138 := allUpTo_succ 137 h137 ck_137
  have h139 := allUpTo_succ 138 h138 ck_138
  have h140 := allUpTo_succ 139 h139 ck_139
  have h141 := allUpTo_succ 140 h140 ck_140
  have h142 := allUpTo_succ 141 h141 ck_141
  have h143 := allUpTo_succ 142 h142 ck_142
  have h144 := allUpTo_succ 143 h143 ck_143
  have h145 := allUpTo_succ 144 h144 ck_144
  have h146 := allUpTo_succ 145 h145 ck_145
  have h147 := allUpTo_succ 146 h146 ck_146
  have h148 := allUpTo_succ 147 h147 ck_147
  have h149 := allUpTo_succ 148 h148 ck_148
  have h150 := allUpTo_succ 149 h149 ck_149
  have h151 := allUpTo_succ 150 h150 ck_150
  have h152 := allUpTo_succ 151 h151 ck_151
  have h153 := allUpTo_succ 152 h152 ck_152
  have h154 := allUpTo_succ 153 h153 ck_153
  have h155 := allUpTo_succ 154 h154 ck_154
  have h156 := allUpTo_succ 155 h155 ck_155
  have h157 := allUpTo_succ 156 h156 ck_156
  have h158 := allUpTo_succ 157 h157 ck_157
  have h159 := allUpTo_succ 158 h158 ck_158
  have h160 := allUpTo_succ 159 h159 ck_159
  have h161 := allUpTo_succ 160 h160 ck_160
  have h162 := allUpTo_succ 161 h161 ck_161
  have h163 := allUpTo_succ 162 h162 ck_162
  have h164 := allUpTo_succ 163 h163 ck_163
  exact h164

theorem ok_all (n : ℕ) (hn : n < NC * W) : ok n = true := by
  have hc := ck_all (n / W) (by unfold NC W at *; omega)
  unfold chk at hc
  exact List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨by unfold W; omega, by unfold W; omega⟩)

theorem rec_of_ok {n : ℕ} (h : ok n = true) :
    (n = 0 → g n = 0) ∧ (n ≠ 0 → n < 3 → g n = 1) ∧
      (3 ≤ n → g n = g (g (n - 1)) + g (n - g (n - 1) - 2)) := by
  simp only [ok, okRec, Bool.and_eq_true] at h
  obtain ⟨h1, _⟩ := h
  refine ⟨fun h0 => ?_, fun h0 h3 => ?_, fun h3 => ?_⟩
  · simpa [h0] using h1
  · simpa [h0, h3] using h1
  · simpa [show n ≠ 0 by omega, show ¬ n < 3 by omega] using h1

theorem bnd_of_ok {n : ℕ} (h : ok n = true) (hn : B ≤ n) : 10000 * g n ≤ U * (n + 2) := by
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

theorem not_tendsto : ¬ Tendsto (fun n : ℕ => (q n : ℝ) / n) atTop (𝓝 (Real.exp 1 / 10)) := by
  intro h
  have hg : Tendsto (fun n : ℕ => (2718 : ℝ) / 10000 + (5436 : ℝ) / 10000 * (1 / (n : ℝ))) atTop
      (𝓝 ((2718 : ℝ) / 10000)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul ((5436 : ℝ) / 10000)
    simpa using this.const_add ((2718 : ℝ) / 10000)
  have hle : ∀ᶠ n : ℕ in atTop, (q n : ℝ) / n ≤
      (2718 : ℝ) / 10000 + (5436 : ℝ) / 10000 * (1 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop B, eventually_gt_atTop 0] with n hB hn0
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have ht := trap n hB
    unfold U at ht
    have ht' : (10000 : ℝ) * q n ≤ 2718 * ((n : ℝ) + 2) := by exact_mod_cast ht
    rw [div_le_iff₀ hn]
    field_simp
    nlinarith
  have := le_of_tendsto_of_tendsto h hg hle
  have he := Real.exp_one_gt_d9
  linarith

theorem solution : ¬ (type_of% @OMA.S_oeis_a171481_lim.main) := by
  intro h
  exact not_tendsto (h q (by simp [q]) (by simp [q]) (by simp [q]) q_rec)

#print axioms solution

end A171481Lim
