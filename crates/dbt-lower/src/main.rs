use std::env;
use std::process::ExitCode;

use dbt_asdl::Sexpr;
use miette::Report;

fn usage() {
    eprintln!("Usage:");
    eprintln!("  dbt-lower parse <spec.lower>");
    eprintln!("  dbt-lower dump-ast <spec.lower>");
    eprintln!("  dbt-lower check <spec.lower>");
    eprintln!("  dbt-lower footprint <spec.lower>");
    eprintln!(
        "  dbt-lower generate <spec.lower> <out.rs> [--parser-mod <path>] [--asdl-mod <path>] [--footprint-file <out.json>]"
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.len() < 2 {
        usage();
        return ExitCode::from(2);
    }

    let cmd = args[0].as_str();
    let path = args[1].as_str();

    match cmd {
        "parse" | "dump-ast" if args.len() == 2 => match dbt_lower::parse_file(path) {
            Ok(spec) => {
                if cmd == "parse" {
                    println!("parsed `{}` ({} declarations)", spec.name, spec.decls.len());
                } else {
                    println!("{}", spec.to_sexpr());
                }
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("{:?}", Report::new(err));
                ExitCode::FAILURE
            }
        },
        "check" if args.len() == 2 => match dbt_lower::Config::new(path).check() {
            Ok(out) => {
                for w in out.warnings {
                    eprintln!("{:?}", Report::new(w));
                }
                println!("checked `{path}` cleanly");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("{:?}", Report::new(err));
                ExitCode::FAILURE
            }
        },
        "footprint" if args.len() == 2 => match dbt_lower::Config::new(path).footprint() {
            Ok(out) => {
                for w in out.warnings {
                    eprintln!("{:?}", Report::new(w));
                }
                println!("{}", out.footprint.to_json_pretty());
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("{:?}", Report::new(err));
                ExitCode::FAILURE
            }
        },
        "generate" if args.len() >= 3 => {
            let mut cfg = dbt_lower::Config::new(path).out_file(&args[2]);
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--parser-mod" if i + 1 < args.len() => {
                        cfg = cfg.parser_mod(&args[i + 1]);
                        i += 2;
                    }
                    "--asdl-mod" if i + 1 < args.len() => {
                        cfg = cfg.asdl_mod(&args[i + 1]);
                        i += 2;
                    }
                    "--footprint-file" if i + 1 < args.len() => {
                        cfg = cfg.footprint_file(&args[i + 1]);
                        i += 2;
                    }
                    _ => {
                        usage();
                        return ExitCode::from(2);
                    }
                }
            }
            match cfg.generate() {
                Ok(out) => {
                    for w in out.warnings {
                        eprintln!("{:?}", Report::new(w));
                    }
                    println!("generated `{}`", args[2]);
                    ExitCode::SUCCESS
                }
                Err(err) => {
                    eprintln!("{:?}", Report::new(err));
                    ExitCode::FAILURE
                }
            }
        }
        _ => {
            usage();
            ExitCode::from(2)
        }
    }
}
