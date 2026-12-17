import Lake
open Lake DSL

package «lean-xmss-fv»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "9628260d5355f7ab5cee0583c1923646150d0fc1"
-- The scheme and its Keccak-256.
require leanxmss from git "https://github.com/ethereum/lean-xmss" @ "2ec7315e0908a743d2e10a41cd6b36ce53c3d91d" / "formal"

@[default_target]
lean_lib LeanXmssFv where
  -- EthLib's modules use the module system, so the modules that import them do too.
  requiresModuleSystem := true

/-- The check of the axioms of the main theorems. -/
lean_lib Checks where
  requiresModuleSystem := true
